# AdaOptimization

[![CI](https://github.com/gomurin0428/AdaOptimization/actions/workflows/ci.yml/badge.svg)](https://github.com/gomurin0428/AdaOptimization/actions/workflows/ci.yml)
[![Proof](https://github.com/gomurin0428/AdaOptimization/actions/workflows/proof.yml/badge.svg)](https://github.com/gomurin0428/AdaOptimization/actions/workflows/proof.yml)

[English](README.md) | **日本語**

Ada 2022 だけで書いた最適化ソルバーです。割当問題・ネットワークフロー、線形計画（LP）、混合整数線形計画（MILP）、凸二次計画（QP）を解きます。答えが正しいことを確かめられないと困るプログラムのために作りました。

- **間違った「最適」を返しません。** 答えには双対価格や Farkas 証明書などの証拠が付き、ソルバーとは別の検査器がその証拠を確かめます。検査器が正しいことは、丸め誤差も含めて、実数の厳密な計算として GNATprove で証明しています。上下限のない変数がある問題では、証明した内容は、元の問題か、係数の違いが [10¹¹ 分の 1](docs/formulations.md#an-optimal-answer) 以内の問題に対して成り立ちます。
- **実行時エラーがないことを証明しています。** ソルバーは SPARK で書いてあり、実際に動くコードを GNATprove で証明しています。オーバーフロー、添字の範囲外、NaN は起きず、指定した反復回数以内に必ず終わります。`pragma Assume` も、証明できない項目の例外指定もありません。
- **途中で止められます。** どのソルバーも前回の続きから再開できるので、合間に[時計やフラグ](#時間制限と途中停止)を見られます。締切の時点で、制約を満たす解か、「まだ見つかっていない」という事実が手元に残ります。
- **装置に組み込めます。** ヒープも再帰も使わず、スタックは問題の大きさによらず 4 KiB 未満です。メモリはすべて呼び出し側が宣言します。解けない問題は例外ではなく状態で返します。
- **依存ライブラリがありません**（GNAT のランタイムだけです）。C API の共有ライブラリも作れます。

対象は、制御装置・検査装置・スケジューラーなどが繰り返し解く、小・中規模（数百変数まで）の密行列の問題です。大規模で疎な問題には [HiGHS](https://highs.dev) などのソルバーを使ってください。その答えを `Optimization.Certificates` で検査することもできます。

## 解ける問題

| パッケージ | 問題 | 解法 | 検証済みの答えの意味 |
|---|---|---|---|
| `Optimization.Flow` | 割当問題、最小費用流、輸送問題（64 ビット整数） | 逐次最短路法 | これより安い解はない。許容誤差のない厳密な結果 |
| `Optimization.LP` | 変数と行に上下限のある線形計画 | 改訂単体法（双対と主） | 許容ギャップ（既定 1.0E-7）を超えて良い実行可能解はない／実行可能解がない／目的関数が限りなく良くなる、のどれか |
| `Optimization.MIP` | 整数変数を含む線形計画。ナップサック、ロット割付、一次元カッティングストックの組み立て手続き付き | 固定サイズのノードプールによる分枝限定法 | 同上。整数変数の値は厳密に整数。ナップサックの容量のように整数だけでできた行は、[厳密に守ります](docs/formulations.md#mixed-integer-linear-programs-optimizationmip)。探索に漏れがないことは、すべての変数に上限と下限がある問題では証明し、それ以外の問題ではテストで確かめています |
| `Optimization.QP` | 凸二次計画。モデル予測制御向けのウォームスタート付き | 主有効制約法 | KKT 条件が成り立ち、許容ギャップを超えて良い実行可能解はない |
| `Optimization.Certificates` | 上のソルバーやほかのソルバーの答えの検査 | 誤差の上限を証明した演算 | 検査器が認めた内容は正しい |

問題の定義、双対値の符号、各状態が何を証明するかは [docs/formulations.md](docs/formulations.md) に、何を証明し、何をテストだけで確かめ、証明が何を前提にするかは [docs/assurance.md](docs/assurance.md) に書いてあります（どちらも英語）。

## 使用例

x₁ + x₂ + 2x₃ ≤ 8、2x₁ + 3x₃ ≤ 12、x ≥ 0 のもとで 3x₁ + 2x₂ + 4x₃ を最大にします（符号を変えて最小化しています）。

```ada
pragma Ada_2022;

with Ada.Text_IO;  use Ada.Text_IO;
with Optimization; use Optimization;
with Optimization.LP;

procedure Solve_LP_Example is
   Model  : constant LP.Dense_Problem (Num_Vars => 3, Num_Rows => 2) :=
     (Num_Vars => 3,
      Num_Rows => 2,
      Sense    => Minimize,
      Cost     => [-3.0, -2.0, -4.0],
      Lower    => [0.0, 0.0, 0.0],
      Upper    => [others => LP.Infinity_Bound],
      A        => [[1.0, 1.0, 2.0],
                   [2.0, 0.0, 3.0]],
      Row_Min  => [others => -LP.Infinity_Bound],
      Row_Max  => [8.0, 12.0]);

   Work   : LP.Workspace (Num_Vars => 3, Num_Rows => 2);
   Result : LP.Solve_Result (Num_Vars => 3, Num_Rows => 2);
begin
   LP.Solve (Model, Work, Result, Max_Iterations => 200);

   case Result.Status is
      when Optimal_Verified =>
         Put_Line ("Minimum:" & Result.Objective'Image);
      when Infeasible_Verified =>
         Put_Line ("Infeasible, proved by a Farkas certificate");
      when Unbounded_Verified =>
         Put_Line ("Unbounded, proved by a ray");
      when others =>
         Put_Line ("No verified answer: " & Result.Status'Image);
   end case;
end Solve_LP_Example;
```

x = (6, 2, 0) で最小値 −22 になります。双対値は `Result.Row_Dual` に入ります。

[examples](examples) には、そのまま動くプログラムがあります。

- [vision_head_assignment.adb](examples/vision_head_assignment.adb): 64 本のノズルと 64 個の部品の組み合わせを、総移動距離が最小になるように決めます。厳密解で、0.5 ミリ秒もかかりません。
- [cutting_stock_1d.adb](examples/cutting_stock_1d.adb): アルミ形材の切り出しを、のこ幅も含めて、使う本数が最小になるように決めます。
- [actuator_mpc_step.adb](examples/actuator_mpc_step.adb): 推力と速度に制限のある直動軸のモデル予測制御です。サンプリング周期ごとに二次計画を 1 回解きます。
- [orders_by_deadline.adb](examples/orders_by_deadline.adb): どの注文を受けるかを 20 ミリ秒以内に答えます。あとで時間のあるときに、同じ探索を最後まで続けます。
- [benchmark.adb](examples/benchmark.adb): 各ソルバーの所要時間を測ります（結果は[下](#速さ)にあります）。

`gprbuild -P optimization_examples.gpr` で `build/bin` にビルドされます。

## Ada から使う

バージョン 0.1.0 が [Alire](https://alire.ada.dev) の索引に登録された後は、次のコマンドで追加できます。

```sh
alr with optimization
```

Alire を使わない場合は、プロジェクトファイルに `with "AdaOptimization のパス/optimization.gpr";` を書きます。使う側のプロジェクトは Ada 2012 のままでかまいません。

GNAT 14.2 以降が必要です。契約を `Ada.Numerics.Big_Numbers` で書いているので、これを含むランタイムを使ってください。できたプログラムにこれが入るのは、`-gnata` を付けてコンパイルした場合だけです。

ソルバーには、問題・作業領域・答えの 3 つを渡します。どれも問題の大きさに合わせて呼び出し側で宣言します。小さなターゲットでは静的領域に置いてください。ほかに使うメモリは 4 KiB 未満のスタックだけです。

自分のコードも SPARK なら、答えを使って証明を先へ進められます。「ほかのどの点もこれより良くない」など、それぞれの状態から何が言えるかは [tests/proof/callers.ads](tests/proof/callers.ads) にあります。

配列の大きさなどの事前条件は、どのビルドでも検査します。`-XADAOPT_CONTRACT_CHECKS=all` を付けると、残りの契約も厳密計算で実行時に検査します。遅くなるので、テスト用です。自分のコードの表明（`pragma Assert` など）で `Optimization.Spec` の関数を呼び、実行時に検査する場合も、この指定が必要です。通常のビルドのライブラリにはこれらの関数のコードがなく、リンクできません。Alire では、自分のプロジェクトの `alire.toml` に次のように書きます。

```toml
[gpr-set-externals]
ADAOPT_CONTRACT_CHECKS = "all"
```

## 時間制限と途中停止

割当を除くすべてのソルバーは、指定した反復回数で止まり、次の呼び出しでその続きから再開します。合間に時計を見れば、時間制限になります。

```ada
LP.Solve (Model, Work, Result, Max_Iterations => 100);
while LP.Is_Stopped (Work) and then Clock < Deadline loop
   LP.Continue (Model, Work, Result, Max_Iterations => 100);
end loop;
```

時計の代わりに、別のタスクが立てるフラグを見れば、途中停止になります。ライブラリの中には、時計もコールバックもタスクもありません。どこで区切っても、反復の道筋と答えは最後の 1 ビットまで同じです。

解き終わる前に時間が来たときは、次のものが手元に残ります。

| パッケージ | 状態 | 答えの中身 |
|---|---|---|
| `Optimization.MIP` | `Feasible_Suboptimal` | それまでに見つかった最良の解と、証明済みの限界。ほかのどの解も、この限界より良くなることはありません |
| `Optimization.LP`、`Optimization.QP` | `Feasible_Suboptimal` | 制約を満たす解と、その目的関数値。最適値との差は分かりません |
| すべて | `Iteration_Limit` | 制約を満たす解がまだありません。フローは、最後まで解いて初めて完成します |

変数 300 個・制約 200 行の線形計画は、1 回で解くと 20 ミリ秒です。これを区切ると、1 回の呼び出しは 100 反復ごとで長くても 13 ミリ秒、10 反復ごとで 2.5 ミリ秒でした。このくらいの区切り方なら、余分な時間はほとんどかかりません。`Optimization.MIP` では、ノードの数（`Max_Solves`）と反復回数（`Max_Iterations`）の両方を区切ってください。

割当だけは、必ず最後まで解きます。時間は費用の並び方で変わり、256 × 256 では平均 4 ミリ秒、私たちの知る最悪の並びで 40 ミリ秒でした。大きさの 3 乗に比例して増えます。

## C などの言語から使う

`gprbuild -P optimization_c.gpr` で、共有ライブラリ `adaoptimization` が `build/c-lib` にできます。必要な Ada ランタイムは中に入っています。Apple シリコンの Mac では、コマンドに `--db src/c_api/gprconfig` を付けてください。ヘッダーは [ada_optimization.h](src/c_api/ada_optimization.h) です。

```c
#include <stdio.h>
#include "ada_optimization.h"

int main(void)
{
    const double cost[] = {-3.0, -2.0, -4.0};
    const double a[] = {1.0, 1.0, 2.0,
                        2.0, 0.0, 3.0};
    const double row_max[] = {8.0, 12.0};
    const adaopt_problem problem = {
        .num_vars = 3, .num_rows = 2,
        .cost = cost, .a = a, .row_max = row_max};
    unsigned char work[4096];  /* see adaopt_lp_workspace_size */
    double x[3];
    adaopt_solution solution = {.x = x};

    if (adaopt_lp_solve(&problem, 200, NULL, work, sizeof work, &solution)
            == ADAOPT_OK
        && solution.status == ADAOPT_OPTIMAL_VERIFIED)
        printf("%g at (%g, %g, %g)\n", solution.objective, x[0], x[1], x[2]);
    return 0;
}
```

```sh
cc example.c -Isrc/c_api -Lbuild/c-lib -ladaoptimization -o example
```

[時間制限](#時間制限と途中停止)を付けるには、`can_continue` が 1 の間だけ続けます。

```c
result = adaopt_lp_solve(&problem, 100, NULL, work, size, &solution);
while (result == ADAOPT_OK && solution.can_continue && !is_late())
    result = adaopt_lp_continue(&problem, 100, NULL, work, size, &solution);
```

呼び出すたびに問題と作業領域の全体を読むので、2〜10 ステップ分の時間が余分にかかります。100 ステップずつに区切れば、ほとんど気になりません。

ライブラリのファイル名は、Linux では `libadaoptimization.so`、macOS では `.dylib`、Windows では `.dll` です。プログラムの起動時に見つかる場所に置いてください。Windows ではプログラムと同じフォルダーに置き、Linux では `LD_LIBRARY_PATH`、macOS では `DYLD_LIBRARY_PATH` にライブラリのフォルダーを加えます。Visual C++ ではインポートライブラリも必要です。次のコマンドで作れます。

```bat
lib /def:src\c_api\adaoptimization.def /machine:x64 /out:adaoptimization.lib
```

どの関数も、ヌルポインター・大きさ・NaN などの引数の誤りを検査します。メモリは確保せず、渡された領域だけを使うので、複数のスレッドから同時に呼び出せます。Python 用の [tests/differential/adaopt.py](tests/differential/adaopt.py) にはすべてのソルバーの宣言が、C# 用の [tests/csharp/AdaOptimization.cs](tests/csharp/AdaOptimization.cs) には線形計画・二次計画・割当問題の宣言があります。

## 速さ

ランダムな問題を解いた平均時間です。証明書の検査を含みます。Intel Core i7-13700K の 1 コアで測りました（GNAT 16.1、`-O2`）。お使いの環境での値は [examples/benchmark.adb](examples/benchmark.adb) で測れます。

| 問題 | 大きさ | 時間 | 費用を少し変えて解き直す時間 |
|---|---|---:|---:|
| 割当問題 | 16 × 16 | 0.008 ms | |
| | 64 × 64 | 0.16 ms | |
| | 256 × 256 | 3.6 ms | |
| 線形計画 | 10 変数、10 行 | 0.010 ms | |
| | 50 変数、30 行 | 0.24 ms | |
| | 100 変数、100 行 | 2.3 ms | |
| | 300 変数、200 行 | 22 ms | |
| 二次計画 | 10 変数、10 行 | 0.035 ms | 0.014 ms |
| | 30 変数、30 行 | 0.55 ms | 0.17 ms |
| | 100 変数、50 行 | 7.5 ms | 2.5 ms |
| 0-1 ナップサック | 20 品目、2 制約 | 1.2 ms | |
| | 30 品目、5 制約 | 13 ms | |
| | 40 品目、5 制約 | 41 ms | |

線形計画では、基底の行列を疎行列用の方法で分解します。大きな問題の多くのように行列の大部分が 0 なら、1 反復の時間はずっと短くなります。上の表の例では、線形計画は要素の 30 %、ナップサックはすべての要素が 0 ではありません。二次計画の 1 反復の時間は、変数の数と行の数の積、そして変数の数の 2 乗に応じて増えます。

## 検証の方法

- **証明**: GNATprove 16.1 で、数千件の検査項目をすべて証明しています。詳細は [docs/proof-report.md](docs/proof-report.md) にあり、変更のたびに [Proof ワークフロー](.github/workflows/proof.yml) で証明し直します。
- **テスト**: すべての契約を実行時に検査するビルドと、検査なしで数万の乱数問題を解くビルドの両方を、Linux・Windows・macOS で動かします。
- **HiGHS との比較**: 退化・実行不能・非有界を含む、数千問のランダムな線形計画・整数計画・二次計画・割当・フローで、状態と目的関数値を比べます。
- **できたコードの検査**: ヒープ・セカンダリスタック・再帰がなく、スタックフレームの大きさが固定であることを確かめます。
- **ミューテーションテスト**: [AdaMutant](https://github.com/gomurin0428/AdaMutant) で、コードと契約を1か所ずつ書き換え、テストか証明が気づくかどうかを調べます。

それぞれ `make prove`、`make test`、`make c-test`、`make diff-test`、`make check` で実行できます。必要なものは [Makefile](Makefile) に書いてあります。

## 制限

- 行列は密行列です。行と変数の組 1 つにつき 8 バイトのメモリを数面分使います。線形計画では、さらに行どうしの組 1 つにつき 12 バイトと、1 行につき 2 KB を使います。`Optimization.Sparse` で圧縮列形式を読み込めますが、密行列に展開します。
- 浮動小数点のソルバーの証明書には許容誤差があります。解は制約を 10⁷ 分の 1 まで破ることがあります。上下限のない変数がある場合、答えは、元の問題か、係数の違いが 10¹¹ 分の 1 以内の問題に対して厳密に正しいものです。係数が 1.0E-6 から 1.0E+6 まで広がるような、スケールの悪い問題は `Numerical_Difficulties` で終わることがあります。
- 変数には、実際にとりうる範囲の上下限を付けるか、付けないかのどちらかにしてください。「上限なし」の代わりに入れた大きな値は、もう一方の限界が近くにあり、解がそこまで遠くに広がっていなければ、害はありません。そうでないときは、1.0E6 あたりから、証明の中の丸め誤差が大きくなりすぎて、答えを検証できなくなることがあります。1.0E20 以上の値は「なし」とみなします。
- `Optimization.QP` の `Q` が半正定値であることは、呼び出し側で保証してください。そうでない場合の多くは検出しますが、すべてではありません。また、`Q` にほぼ平らな方向があり、変数に上下限がないと、最小点がとても遠く、値が 1.0E7 以上になることがあります。そのような答えは検証できないことが多く、`Numerical_Difficulties` で終わります。
- `Optimization.MIP` の探索木は、ほかの分枝限定法と同じく大きくなることがあります。[時間制限](#時間制限と途中停止)を付け、途中で終わったときは、それまでの最良の解と証明済みの限界を使ってください。
- バージョン 1.0 までは API を変えることがあります。

## 関連プロジェクト

SMB クライアントの [AdaSMB](https://github.com/gomurin0428/AdaSMB) と、画像処理の [AdaMachineVision](https://github.com/gomurin0428/AdaMachineVision) も、同じ方法で作っています。

## ライセンス

[MIT](LICENSE-MIT) と [Apache-2.0](LICENSE-APACHE) のどちらかを選べます。
