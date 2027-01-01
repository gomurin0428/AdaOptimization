/* sigaction and sigaltstack, though the language is ISO C */
#define _DEFAULT_SOURCE
#define _DARWIN_C_SOURCE

#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#if defined(__linux__)
#  include <dirent.h>
#elif defined(__APPLE__)
#  include <mach/mach.h>
#endif

#include "ada_optimization.h"
#include "test_c_api.h"

/* The library was loaded before main. It must have left the signals of this
 * program as they were: the runtime of another language may need them, and the
 * programs that this one starts inherit what it blocks. */
static int check_signals(void)
{
    int failures = 0;
#if !defined(_WIN32)
    static const int signals[7] =
        {SIGILL, SIGABRT, SIGBUS, SIGFPE, SIGSEGV, SIGINT, SIGTERM};
    struct sigaction action;
    sigset_t blocked;
    stack_t stack;
    int i;

    if (sigprocmask(SIG_BLOCK, NULL, &blocked) != 0) {
        printf("FAILED: sigprocmask\n");
        return 1;
    }
    for (i = 0; i < 7; ++i) {
        if (sigaction(signals[i], NULL, &action) != 0
            || action.sa_handler != SIG_DFL) {
            printf("FAILED: signal %d has a handler\n", signals[i]);
            ++failures;
        }
        if (sigismember(&blocked, signals[i])) {
            printf("FAILED: signal %d is blocked\n", signals[i]);
            ++failures;
        }
    }
    if (sigaltstack(NULL, &stack) != 0 || !(stack.ss_flags & SS_DISABLE)) {
        printf("FAILED: there is an alternate signal stack\n");
        ++failures;
    }
#endif
    return failures;
}

/* Nor must it have started a thread. (Windows starts some of its own.) */
static int check_threads(void)
{
    int threads = 1;
#if defined(__linux__)
    DIR *tasks = opendir("/proc/self/task");
    const struct dirent *entry;

    threads = 0;
    while (tasks != NULL && (entry = readdir(tasks)) != NULL) {
        threads += entry->d_name[0] != '.';
    }
    if (tasks != NULL) {
        closedir(tasks);
    }
#elif defined(__APPLE__)
    thread_act_array_t list;
    mach_msg_type_number_t count = 0;

    if (task_threads(mach_task_self(), &list, &count) == KERN_SUCCESS) {
        threads = (int)count;
    }
#endif
    if (threads != 1) {
        printf("FAILED: %d threads\n", threads);
        return 1;
    }
    return 0;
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
    int failures = check_signals() + check_threads() + check_bad_pointers();
    failures += test_c_api(0, 0);
    return failures == 0 ? EXIT_SUCCESS : EXIT_FAILURE;
}
