import BodyCompatibility
import Composed
import BodyRoutes
import BodyBatch
import JumpEntry
import BranchEntry
import BodyRequirements
import BodyFile
import BodyStandard
import BodyDispatch
import BodyReadRuntime
import BodyIdentityRuntime
import BodyGlobals
import BodyProjection
import BodySelected
import Wire
import StringConversion
import ReturnLaw
import Evidence
import FrameDetails
import ContractDetails
import Differences
import BlockGuards

open Lean Flow

-- Graph-only input remains available for the independent development audit.
private def audit (input output : IO.FS.Stream) : IO Unit := do
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match Json.parse line >>= decode with
    | .ok req => output.putStrLn (if check req then "yes" else "no")
    | .error _ => output.putStrLn "invalid"
    output.flush

-- Each ASCII header is followed by the two unmodified binary strings.
-- Do not decode IBF through a UTF-8 string or the JSON layer.
private def readBytes (input : IO.FS.Stream) (size : Nat) : IO ByteArray := do
  let mut buf := ByteArray.empty
  for _ in [:size] do
    if buf.size == size then break
    let chunk ← input.read (min 65536 (size - buf.size)).toUSize
    if chunk.isEmpty then throw (IO.userError "incomplete IBF packet")
    buf := buf ++ chunk
  return buf

private def describe (flags : Nat) (result : Except String (Option Nat)) : String :=
  match result with
  | .ok (some 0) => "iseq:0"
  | .ok (some n) =>
    let kind := match flags with
      | 1073741824 => "composed"
      | 536870912 => "block-guards"
      | 268435456 => "preserved-stack"
      | 131072 => "method-alias"
      | 262144 => "repeated-read"
      | 524288 => "return-guards"
      | 1048576 => "conversion-guards"
      | 2097152 => "identity"
      | 4194304 => "global-alias"
      | 8388608 => "integer-order"
      | 16777216 => "array-index"
      | 67108864 => "unobserved-forward-jumps"
      | 33554432 => "literal-interpolation"
      | 65536 => "nil-comparison"
      | 32768 => "boolean-negation"
      | 16384 => "yield-guards"
      | 8192 => "sync-yield"
      | 4096 => "combined"
      | 2048 => "endless-slice"
      | 1024 => "hash-key-alias"
      | 512 => "program-name-alias"
      | 256 => "string-concatenation"
      | 128 => "numeric-predicates"
      | 64 => "exception-construction"
      | 32 => "returns"
      | 16 => "string-conversion"
      | 8 => "guards"
      | _ => "flow"
    s!"{kind}:{n}"
  | .ok none => "no"
  | .error reason => "error:" ++ reason

private def verdict (flags : Nat) (args : List String) (a b : IBF.Input)
    (prior : Option Site.Exec.Batch.Saved) : String × Option Site.Exec.Batch.Saved :=
  let result := match flags with
    | 536870912 => (BlockGuards.verify args a b,prior)
    | 268435456 => (GuardIBF.preserved args a b,prior)
    | 64 | 128 | 256 | 512 | 1024 | 2048 | 4096 | 32768 | 65536 | 131072 | 262144
    | 524288 | 1048576 | 2097152 | 4194304 | 8388608 | 16777216 | 33554432 | 67108864 | 1073741824 =>
      Site.Details.dispatch flags args prior a b
    | 16384 => (YieldGuards.verify args a b,prior)
    | 8192 => (YieldLaw.verify args a b,prior)
    | 32 => (ReturnLaw.verify args a b,prior)
    | 16 => (StringConversion.verify a b,prior)
    | 8 => (Site.Exec.Frames.guards a b,prior)
    | _ => (Images.decideIBF flags a b,prior)
  (describe flags result.1,result.2)

private def readText (input : IO.FS.Stream) (size : String) : IO String := do
  let some n := size.toNat? | throw (IO.userError "invalid answer")
  if n > 2^20 then throw (IO.userError "oversize answer")
  let some text := String.fromUTF8? (← readBytes input n) | throw (IO.userError "invalid answer")
  return text

private def serve (input output : IO.FS.Stream) : IO Unit := do
  output.putStrLn ("ibf-v1 " ++ String.intercalate " " IBF.names.toList)
  output.flush
  let mut previous := none
  let mut pending : Option Scoped.Pending := none
  let mut bound : Option Scoped.External.Bound := none
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let fields := line.trim.splitOn " "
    -- A reply must be the very next packet, including on failure. Do not
    -- let an answer for another comparison select a cached proof.
    let current := pending
    pending := none
    let policy := bound
    bound := none
    if let seq::"sites"::flag::sa::ha::sb::hb::args := fields then
      let some [id,mode,sizeA,hashA,sizeB,hashB] := [seq,flag,sa,ha,sb,hb].mapM String.toNat?
        | throw (IO.userError "invalid sites query")
      if sizeA ≥ 2^32 || sizeB ≥ 2^32 then throw (IO.userError "invalid sites header")
      let a ← readBytes input sizeA
      let b ← readBytes input sizeB
      let response := ContractDetails.report mode args ⟨a,hashA⟩ ⟨b,hashB⟩
      output.putStrLn s!"{id}:{response.compress}"
      output.flush
      continue
    if let [seq,"hypothesis",sa,ha,sb,hb] := fields then
      let some [id,sizeA,hashA,sizeB,hashB] := [seq,sa,ha,sb,hb].mapM String.toNat?
        | throw (IO.userError "invalid hypothesis query")
      if sizeA ≥ 2^32 || sizeB ≥ 2^32 then throw (IO.userError "invalid hypothesis header")
      let a ← readBytes input sizeA
      let b ← readBytes input sizeB
      let response := Site.Details.hypothetical ⟨a,hashA⟩ ⟨b,hashB⟩
      output.putStrLn s!"{id}:{response.compress}"
      output.flush
      continue
    if let [seq,"delta",flag,sa,ha,sb,hb] := fields then
      let some [id,mode,sizeA,hashA,sizeB,hashB] := [seq,flag,sa,ha,sb,hb].mapM String.toNat?
        | throw (IO.userError "invalid difference query")
      if mode > 3 || sizeA ≥ 2^32 || sizeB ≥ 2^32 then throw (IO.userError "invalid difference header")
      let a ← readBytes input sizeA
      let b ← readBytes input sizeB
      let response := Differences.report mode ⟨a,hashA⟩ ⟨b,hashB⟩
      output.putStrLn s!"{id}:{response.compress}"
      output.flush
      continue
    if let [seq,"paths",keep,sa,ha,sb,hb] := fields then
      let some [id,mode,sizeA,hashA,sizeB,hashB] := [seq,keep,sa,ha,sb,hb].mapM String.toNat?
        | throw (IO.userError "invalid guard query")
      if mode > 1 || sizeA ≥ 2^32 || sizeB ≥ 2^32 then throw (IO.userError "invalid guard header")
      let a ← readBytes input sizeA
      let b ← readBytes input sizeB
      let response := Site.Exec.Frames.report (mode == 1) ⟨a,hashA⟩ ⟨b,hashB⟩
      output.putStrLn s!"{id}:{response.compress}"
      output.flush
      continue
    if let [seq,command,size] := fields then
      let some id := seq.toNat? | throw (IO.userError "invalid sequence")
      let text ← readText input size
      if command == "bind" then
        bound := Scoped.External.bindPolicy current text
        output.putStrLn (if bound.isSome then s!"{id}:bound" else s!"{id}:no")
      else if command == "submit" then
        let answer := Scoped.External.submit policy text
        output.putStrLn (match answer with
          | some n => s!"{id}:trusted:{n}"
          | none => s!"{id}:no")
      else if command == "confirm" then
        let answer := Scoped.confirm current text
        output.putStrLn (match answer with
          | some n => s!"{id}:scoped:{n}"
          | none => s!"{id}:no")
      else throw (IO.userError "unknown command")
      output.flush
      continue
    if let [seq,request,sa,ha,sb,hb,scope] := fields then
      if request == "ask" || request == "ask-guards" then
        let some [id,sizeA,hashA,sizeB,hashB] := [seq,sa,ha,sb,hb].mapM String.toNat?
          | throw (IO.userError "invalid question")
        if sizeA ≥ 2^32 || sizeB ≥ 2^32 || scope.length != 64 then
          throw (IO.userError "invalid question header")
        let a ← readBytes input sizeA
        let b ← readBytes input sizeB
        let (response,next) := Scoped.ask (request == "ask-guards") ⟨id,scope⟩ ⟨a,hashA⟩ ⟨b,hashB⟩
        pending := next
        output.putStrLn s!"{id}:{response.compress}"
        output.flush
        continue
    let some [id, flags, sizeA, hashA, sizeB, hashB] := (fields.take 6).mapM String.toNat?
      | throw (IO.userError "invalid IBF packet")
    let args := fields.drop 6
    if (flags > 4 && ![8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,268435456,536870912,1073741824].contains flags) || (flags < 32 && !args.isEmpty) ||
       sizeA ≥ 2^32 || sizeB ≥ 2^32 then throw (IO.userError "invalid IBF header")
    let a ← readBytes input sizeA
    let b ← readBytes input sizeB
    let (response,next) := verdict flags args ⟨a,hashA⟩ ⟨b,hashB⟩ previous
    previous := next
    output.putStrLn s!"{id}:{response}"
    output.flush

def main (args : List String) : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  match args with
  | [] => audit input output
  | ["--ibf"] => serve input output
  | _ => throw (IO.userError "unknown mode")
