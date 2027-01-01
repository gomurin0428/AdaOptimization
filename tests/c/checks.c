#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "checks.h"

int check_count = 0;
int failure_count = 0;
int stop_at_failure = 0;

void check(int is_right, const char *file, int line, const char *text)
{
    ++check_count;
    if (!is_right) {
        ++failure_count;
        printf("FAILED: %s:%d: %s\n", file, line, text);
        if (stop_at_failure)
            exit(EXIT_FAILURE);
    }
}

int is_near(double a, double b)
{
    return fabs(a - b) <= 1e-6;
}

void fill(double *values, int count, double value)
{
    int i;
    for (i = 0; i < count; ++i)
        values[i] = value;
}

void *allocate(size_t size)
{
    void *memory = malloc(size);
    if (size == 0 || memory == NULL) {
        printf("no workspace\n");
        exit(EXIT_FAILURE);
    }
    /* Whatever is in the workspace must not matter. */
    memset(memory, 0xA5, size);
    return memory;
}
