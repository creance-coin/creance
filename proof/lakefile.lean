import Lake
open Lake DSL

package «creance» where
  leanOptions := #[⟨`pp.unicode.fun, true⟩]

require blanc from git
  "https://github.com/skbaek/blanc.git" @ "5048a51fb108d8d71dd58c897c4c62c8bff3b437"

@[default_target]
lean_lib «Creance»
