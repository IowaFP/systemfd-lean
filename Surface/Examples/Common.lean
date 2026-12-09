import Surface.Global
import Surface.Term

import Translation.Global


namespace TM

def isNotOk : TM α -> Bool
| .ok _ => false
| .error _ => true

def isOk : TM α -> Bool := λ x => !isNotOk x

end TM
