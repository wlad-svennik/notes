import Range
namespace Wall
set_option maxRecDepth 20000
set_option maxHeartbeats 90000000
theorem t2304 : Span program 2304 16 := span (by decide +kernel)
theorem t2320 : Span program 2320 16 := span (by decide +kernel)
theorem t2336 : Span program 2336 8 := span (by decide +kernel)
end Wall
