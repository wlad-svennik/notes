import Range
namespace Wall
set_option maxRecDepth 20000
set_option maxHeartbeats 90000000
theorem t2688 : Span program 2688 16 := span (by decide +kernel)
theorem t2704 : Span program 2704 16 := span (by decide +kernel)
theorem t2720 : Span program 2720 10 := span (by decide +kernel)
end Wall
