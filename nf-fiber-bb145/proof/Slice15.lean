import Range
namespace Wall
set_option maxRecDepth 20000
set_option maxHeartbeats 90000000
theorem t1920 : Span program 1920 16 := span (by decide +kernel)
theorem t1936 : Span program 1936 16 := span (by decide +kernel)
theorem t1952 : Span program 1952 16 := span (by decide +kernel)
theorem t1968 : Span program 1968 16 := span (by decide +kernel)
theorem t1984 : Span program 1984 1 := span (by decide +kernel)
end Wall
