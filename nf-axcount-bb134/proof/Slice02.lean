import Range
namespace Wall
set_option maxRecDepth 20000
set_option maxHeartbeats 90000000
theorem t256 : Span program 256 16 := span (by decide +kernel)
theorem t272 : Span program 272 16 := span (by decide +kernel)
theorem t288 : Span program 288 16 := span (by decide +kernel)
theorem t304 : Span program 304 16 := span (by decide +kernel)
theorem t320 : Span program 320 16 := span (by decide +kernel)
theorem t336 : Span program 336 16 := span (by decide +kernel)
theorem t352 : Span program 352 16 := span (by decide +kernel)
theorem t368 : Span program 368 16 := span (by decide +kernel)
end Wall
