/-- `zeroize_excluded T "reason"`: `T` has no zeroize counterpart (checked: transferring it fails), for the reason
given. -/
elab "zeroize_excluded " id:ident reason:str : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  if reason.getString.trimAscii.isEmpty then throwError "{n}: give the reason it has no counterpart"
  let m := counterparts (← getEnv)
  let ok ← liftTermElabM do
    try
      let _ ← check m n
      return true
    catch _ => return false
  if ok then throwError "{n} can be transferred: declare it with zeroize_stmt% and zeroize_pf%"
