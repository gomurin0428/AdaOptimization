/* What the C tests share: checks that are counted, and small helpers. */
#ifndef CHECKS_H
#define CHECKS_H

#include <stddef.h>

extern int check_count, failure_count;
extern int stop_at_failure;     /* 1: the first failure ends the program. */

#define CHECK(condition)                                                    \
    check((condition) != 0, __FILE__, __LINE__, #condition)

void check(int is_right, const char *file, int line, const char *text);
int is_near(double a, double b);
void fill(double *values, int count, double value);

/* Memory of this size, full of numbers that make no sense */
void *allocate(size_t size);

#endif
