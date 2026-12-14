-- import SystemFD
import Core
import Surface
import Translation

def hello : String := "world"

def main : IO Unit :=
  IO.println s!"Hello, {hello}!"
