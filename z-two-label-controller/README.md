# Two-label Z controller search

The table here has **150 working states** and uses the 194-symbol two-label word. It ties the [existing Z bound](../z-bb150/). No 149-state replacement passed these checks.

The only incoming edge to state 148 comes from state 61 on one. Sending it to 1L60 and sending state 48 on zero to 0L62 leaves three failed controller probes. All three concern the transfer from L into C in the observation routine.

## Reproduce

Run from this directory with GCC and assertions enabled.

```sh
g++ -O3 -std=c++20 exhaustive.cpp -o exhaustive
g++ -O3 -std=c++20 test.cpp -o test
./exhaustive > actual.log && diff -u exhaustive.log actual.log
./test > actual.txt && diff -u results.txt actual.txt
```

The first program fixes the register engine, halt edge and instruction windows. It tries all 596 redirects to retained working states. A second edit must occur on the first failing trace or the same failure will recur. Of 5,070,590 edits tested, none passed all 3,897 probes within the route budget.

The second program lets the two internal loop addresses change and tests all 355,216 pairs of redirects at 61 on one and 48 on zero. Four pass the 16 local checks. Each breaks other probes. It also varies bits 10 through 31 of the loop address. Of 4,194,304 choices, one works on the original table. After the bypass, 100 complete the cycle and none exits correctly.

The first line of `dyn` counts instructions and probes. Subsequent lines give source and destination IDs, entry state, head position, input window, required selector, support mask and output window. Both programs check the original table against the supplied probes. These bounded searches establish no general lower bound.
