#include <stdlib.h>

#include "test_c_api.h"

int main(void)
{
    return test_c_api(0) == 0 ? EXIT_SUCCESS : EXIT_FAILURE;
}
