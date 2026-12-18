import Range
namespace Wall
set_option maxRecDepth 20000
set_option maxHeartbeats 90000000
theorem t1792 : Span program 1792 16 := span (by decide +kernel)
theorem t1808 : Span program 1808 14 := span (by decide +kernel)
end Wall
