import Core.Metatheory.Erasure.Definition
import Core.Reduction
import Core.Untyped.Definition

open Lilac
open LeanSubst

namespace Core

def erasure_data_prop {vm : Vec Term m} {vcm : Vec Constructor m}:
  Term.IsData v vm vcm → Untyped.Term.IsData (vm.map Term.erase) (vcm.map Constructor.erase) := by sorry
