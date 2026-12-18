import Range
namespace Wall
set_option maxRecDepth 20000
set_option maxHeartbeats 90000000
theorem t2048 : Span program 2048 16 := span (by decide +kernel)
theorem t2064 : Span program 2064 6 := span (by decide +kernel)
end Wall
