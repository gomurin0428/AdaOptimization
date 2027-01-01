// Random programs with small integers in bounded integer variables, solved by
// HiGHS with default options and by trying all points.
// usage: hunt FIRST COUNT
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <random>
#include <string>
#include <vector>

#include "Highs.h"

struct Problem {
  int n, m;
  std::vector<int> cost, upper;
  std::vector<std::vector<int>> a;
  std::vector<int> low, high;  // of the rows
};
const int kNone = 1000000;

static Problem make(unsigned number) {
  std::mt19937 rng(number);
  auto pick = [&](int low, int high) {
    return low + static_cast<int>(rng() % static_cast<unsigned>(high - low + 1));
  };
  Problem p;
  p.n = pick(4, 9);
  p.m = pick(2, 6);
  const bool general = pick(1, 3) == 1;
  const int steep = pick(1, 3);
  for (int j = 0; j < p.n; j++) {
    p.cost.push_back(pick(1, 4) == 1 ? 0 : pick(-5, 5));
    p.upper.push_back(general && pick(1, 4) == 1 ? pick(2, 3) : 1);
  }
  std::vector<int> point;
  for (int j = 0; j < p.n; j++) point.push_back(pick(0, p.upper[j]));
  const bool feasible = pick(1, 5) != 1;
  for (int i = 0; i < p.m; i++) {
    std::vector<int> row(p.n, 0);
    const int size = pick(2, std::min(6, p.n));
    for (int k = 0; k < size; k++) {
      int v = pick(1, 2) == 1 ? 1 : pick(1, steep);
      row[pick(0, p.n - 1)] = pick(1, 3) == 1 ? -v : v;
    }
    int value = 0;
    for (int j = 0; j < p.n; j++) value += row[j] * point[j];
    if (!feasible) value += pick(-2, 2);
    const int kind = pick(1, 5);
    p.a.push_back(row);
    p.low.push_back(kind <= 2 ? value : kind == 3 ? -kNone : value - pick(0, 1));
    p.high.push_back(kind <= 2 ? value : kind == 4 ? kNone : value + pick(0, 1));
  }
  return p;
}

static bool brute(const Problem& p, int& best) {
  std::vector<int> x(p.n, 0), row(p.m, 0);
  bool found = false;
  while (true) {
    bool ok = true;
    for (int i = 0; i < p.m && ok; i++) {
      int value = 0;
      for (int j = 0; j < p.n; j++) value += p.a[i][j] * x[j];
      ok = value >= p.low[i] && value <= p.high[i];
    }
    if (ok) {
      int value = 0;
      for (int j = 0; j < p.n; j++) value += p.cost[j] * x[j];
      if (!found || value < best) best = value;
      found = true;
    }
    int j = 0;
    while (j < p.n && x[j] == p.upper[j]) x[j++] = 0;
    if (j == p.n) return found;
    x[j]++;
  }
}

static HighsModelStatus solve(Highs& highs, const Problem& p, int rule_off,
                              bool presolve, double& value) {
  HighsModel model;
  HighsLp& lp = model.lp_;
  lp.num_col_ = p.n;
  lp.num_row_ = p.m;
  lp.a_matrix_.format_ = MatrixFormat::kRowwise;
  lp.a_matrix_.start_.assign(1, 0);
  for (int j = 0; j < p.n; j++) {
    lp.col_cost_.push_back(p.cost[j]);
    lp.col_lower_.push_back(0);
    lp.col_upper_.push_back(p.upper[j]);
    lp.integrality_.push_back(HighsVarType::kInteger);
  }
  for (int i = 0; i < p.m; i++) {
    lp.row_lower_.push_back(p.low[i] == -kNone ? -kHighsInf : p.low[i]);
    lp.row_upper_.push_back(p.high[i] == kNone ? kHighsInf : p.high[i]);
    for (int j = 0; j < p.n; j++)
      if (p.a[i][j]) {
        lp.a_matrix_.index_.push_back(j);
        lp.a_matrix_.value_.push_back(p.a[i][j]);
      }
    lp.a_matrix_.start_.push_back(
        static_cast<HighsInt>(lp.a_matrix_.index_.size()));
  }
  highs.clearSolver();
  highs.setOptionValue("presolve", presolve ? "choose" : "off");
  highs.setOptionValue("presolve_rule_off", static_cast<HighsInt>(rule_off));
  highs.passModel(model);
  highs.run();
  value = highs.getInfo().objective_function_value;
  return highs.getModelStatus();
}

static void print(const Problem& p) {
  auto line = [&](const std::vector<int>& row) {
    for (int j = 0; j < p.n; j++)
      std::printf(" %c %d x%d", row[j] < 0 ? '-' : '+', std::abs(row[j]), j + 1);
  };
  std::printf("min\n obj:");
  line(p.cost);
  std::printf("\nst\n");
  for (int i = 0; i < p.m; i++) {
    if (p.low[i] == p.high[i]) {
      std::printf(" c%d:", i + 1), line(p.a[i]);
      std::printf(" = %d\n", p.low[i]);
      continue;
    }
    if (p.low[i] != -kNone) {
      std::printf(" c%da:", i + 1), line(p.a[i]);
      std::printf(" >= %d\n", p.low[i]);
    }
    if (p.high[i] != kNone) {
      std::printf(" c%db:", i + 1), line(p.a[i]);
      std::printf(" <= %d\n", p.high[i]);
    }
  }
  std::printf("bounds\n");
  for (int j = 0; j < p.n; j++) std::printf(" x%d <= %d\n", j + 1, p.upper[j]);
  std::printf("general\n");
  for (int j = 0; j < p.n; j++) std::printf(" x%d", j + 1);
  std::printf("\nend\n");
}

int main(int argc, char** argv) {
  const unsigned first = std::strtoul(argv[1], nullptr, 10),
                 count = std::strtoul(argv[2], nullptr, 10);
  Highs highs;
  highs.setOptionValue("output_flag", false);
  highs.setOptionValue("threads", 1);
  highs.setOptionValue("mip_rel_gap", 0.0);
  highs.setOptionValue("mip_abs_gap", 0.0);
  std::map<std::string, int> seen;
  int shown = 0;
  for (unsigned number = first; number < first + count; number++) {
    const Problem p = make(number);
    int best = 0;
    const bool feasible = brute(p, best);
    auto right = [&](HighsModelStatus status, double value) {
      return feasible ? status == HighsModelStatus::kOptimal &&
                            std::fabs(value - best) < 1e-6
                      : status == HighsModelStatus::kInfeasible;
    };
    double value;
    const HighsModelStatus status = solve(highs, p, 0, true, value);
    if (right(status, value)) {
      seen[feasible ? "right, optimal" : "right, infeasible"]++;
      continue;
    }
    std::string what =
        "WRONG: " + highs.modelStatusToString(status) +
        (feasible ? status == HighsModelStatus::kOptimal
                        ? " with another value"
                        : " instead of Optimal"
                  : " instead of Infeasible");
    double other;
    const HighsModelStatus without = solve(highs, p, 65536, true, other);
    what += right(without, other) ? "; right without Enumeration"
                                  : "; also wrong without Enumeration";
    const HighsModelStatus plain = solve(highs, p, 0, false, other);
    what += right(plain, other) ? "; right without presolve"
                                : "; also wrong without presolve";
    seen[what]++;
    if (shown++ < 2) {
      std::printf("number %u: %s (value %g, right %s %d)\n", number,
                  what.c_str(), value, feasible ? "optimal" : "infeasible",
                  best);
      print(p);
    }
  }
  for (const auto& entry : seen)
    std::printf("%8d %s\n", entry.second, entry.first.c_str());
}
