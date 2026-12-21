import Range
namespace Wall
set_option maxRecDepth 20000
set_option maxHeartbeats 90000000
theorem t2176 : Span program 2176 16 := span (by decide +kernel)
theorem t2192 : Span program 2192 15 := span (by decide +kernel)
end Wall
