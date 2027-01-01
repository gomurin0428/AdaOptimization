#ifndef TEST_C_API_H
#define TEST_C_API_H

/* Runs the tests, up to the first failure if asked to, and returns the number
 * of failures. Where every contract is checked (slow_library), a call takes a
 * hundred times as long, and one test then makes fewer of them. */
int test_c_api(int stop_at_first, int slow_library);

/* The parts of them in test_arguments.c and test_parts.c */
void test_wrong_arguments(void);
void test_parts(int is_slow);

#endif
