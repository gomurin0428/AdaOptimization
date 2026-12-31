/* sigaction and sigaltstack, though the language is ISO C */
#define _DEFAULT_SOURCE
#define _DARWIN_C_SOURCE

#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#include "ada_optimization.h"
#include "test_c_api.h"

/* The library was loaded before main. It must have left the signals of this
 * program as they were: the runtime of another language may need them. */
static int check_signals(void)
{
    int failures = 0;
#if !defined(_WIN32)
    static const int signals[5] = {SIGILL, SIGABRT, SIGBUS, SIGFPE, SIGSEGV};
    struct sigaction action;
    stack_t stack;
    int i;

    for (i = 0; i < 5; ++i) {
        if (sigaction(signals[i], NULL, &action) != 0
            || action.sa_handler != SIG_DFL) {
            printf("FAILED: signal %d has a handler\n", signals[i]);
            ++failures;
        }
    }
    if (sigaltstack(NULL, &stack) != 0 || !(stack.ss_flags & SS_DISABLE)) {
#  if defined(__APPLE__)
        printf("an alternate signal stack, as the header says\n");
#  else
        printf("FAILED: there is an alternate signal stack\n");
        ++failures;
#  endif
    }
#endif
    return failures;
}

/* On Windows, using a bad pointer is an exception. It must come back as a
 * result code, and not make the program hang. */
static int check_bad_pointers(void)
{
    int failures = 0;
#ifdef _WIN32
    static double workspace[4096];
    adaopt_solution solution = {0};
    adaopt_problem *bad = (adaopt_problem *)(uintptr_t)8;
    if (adaopt_lp_solve(bad, 10, NULL, workspace, sizeof workspace, &solution)
        != ADAOPT_INTERNAL_ERROR) {
        printf("FAILED: a bad pointer\n");
        ++failures;
    }
#endif
    return failures;
}

int main(void)
{
    int failures = check_signals() + check_bad_pointers();
    failures += test_c_api(0, 0);
    return failures == 0 ? EXIT_SUCCESS : EXIT_FAILURE;
}
