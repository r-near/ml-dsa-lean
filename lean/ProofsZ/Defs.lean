import ProofsZ.Transfer
import Proofs.SkWellFormed
import Proofs.APIInternal
import Proofs.API
import Proofs.Sign

/-!
# Definitions of lean/Proofs transferred to the zeroize build

The headline statements use four definitions of lean/Proofs whose bodies call functions of the default build. Each is
transferred here: `ProofsZ.d` is the body of `Proofs.d` with those functions replaced by their zeroize counterparts, and
`ZDef.d : @ProofsZ.d = @Proofs.d` proves the two equal (lean/ProofsZ/Transfer then replaces `Proofs.d` in statements).
-/

def ProofsZ.skWellFormedAPI := zeroize_def% Proofs.skWellFormedAPI
theorem ZDef.skWellFormedAPI : @ProofsZ.skWellFormedAPI = @Proofs.skWellFormedAPI :=
  zeroize_def_eq% Proofs.skWellFormedAPI

def ProofsZ.APIInternal.signInternalAPI := zeroize_def% Proofs.APIInternal.signInternalAPI
theorem ZDef.APIInternal.signInternalAPI :
    @ProofsZ.APIInternal.signInternalAPI = @Proofs.APIInternal.signInternalAPI :=
  zeroize_def_eq% Proofs.APIInternal.signInternalAPI

def ProofsZ.API.signAPI := zeroize_def% Proofs.API.signAPI
theorem ZDef.API.signAPI : @ProofsZ.API.signAPI = @Proofs.API.signAPI := zeroize_def_eq% Proofs.API.signAPI

def ProofsZ.Sign.prepSk := zeroize_def% Proofs.Sign.prepSk
theorem ZDef.Sign.prepSk : @ProofsZ.Sign.prepSk = @Proofs.Sign.prepSk := zeroize_def_eq% Proofs.Sign.prepSk
