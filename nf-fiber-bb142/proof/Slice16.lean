import Range
namespace Wall
set_option maxRecDepth 20000
set_option maxHeartbeats 90000000
theorem t2048 : Span program 2048 3 := span (by decide +kernel)
end Wall
