import MokaSpec
def main : IO Unit := do
  for (name, text) in MokaSpec.allGenerated do
    IO.FS.writeFile ("../test/" ++ name) text
