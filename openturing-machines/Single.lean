import LeanChecker

/- Lean's command-line checker groups all descendants of a namespace.
Use the same kernel checker for just this module. Its two child modules
are checked independently in verify.sh. -/
#eval replayFromImports `OpenTuring.Machine.Packed
