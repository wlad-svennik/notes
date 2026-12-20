import Range
namespace Wall
set_option maxRecDepth 20000
set_option maxHeartbeats 90000000
theorem t3584 : Span program 3584 16 := span (by decide +kernel)
theorem t3600 : Span program 3600 13 := span (by decide +kernel)
end Wall
