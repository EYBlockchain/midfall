import Midfall.Compiler.Decider.Reusable
import Midfall.Compiler.Coverage.Vm.RuntimeWrites
import Midfall.Compiler.Coverage.Vm.RuntimeTracks
import Midfall.Compiler.Coverage.Vm.RuntimeTape
import Midfall.Compiler.Coverage.Vm.RuntimeSpill
import Midfall.Compiler.Coverage.Vm.RuntimeSelector
import Midfall.Compiler.Coverage.Vm.RuntimeSelScale
import Midfall.Compiler.Coverage.Vm.RuntimeSelHead
import Midfall.Compiler.Coverage.Vm.RuntimeScript
import Midfall.Compiler.Coverage.Vm.RuntimeRegisters
import Midfall.Compiler.Coverage.Vm.RuntimeReduce
import Midfall.Compiler.Coverage.Vm.RuntimePointer
import Midfall.Compiler.Coverage.Vm.RuntimePacket
import Midfall.Compiler.Coverage.Vm.RuntimeOffset
import Midfall.Compiler.Coverage.Vm.RuntimeMain
import Midfall.Compiler.Coverage.Vm.RuntimeLoop
import Midfall.Compiler.Coverage.Vm.RuntimeHere
import Midfall.Compiler.Coverage.Vm.RuntimeGates
import Midfall.Compiler.Coverage.Vm.RuntimeFamilies
import Midfall.Compiler.Coverage.Vm.RuntimeExpression
import Midfall.Compiler.Coverage.Vm.RuntimeDrive
import Midfall.Compiler.Coverage.Vm.RuntimeCore
import Midfall.Compiler.Coverage.Vm.RuntimeConstant
import Midfall.Compiler.Coverage.Vm.RuntimeCallbacks
import Midfall.Compiler.Coverage.Vm.RuntimeBoard
import Midfall.Compiler.Coverage.SyntaxTranscriptSig
import Midfall.Compiler.Coverage.SyntaxSeen
import Midfall.Compiler.Coverage.SyntaxQuotientScope
import Midfall.Compiler.Coverage.SyntaxQuotient
import Midfall.Compiler.Coverage.SyntaxPatches
import Midfall.Compiler.Coverage.SyntaxPatchWindow
import Midfall.Compiler.Coverage.SyntaxPatchForm
import Midfall.Compiler.Coverage.SyntaxPatch
import Midfall.Compiler.Coverage.SyntaxOptimizerInput
import Midfall.Compiler.Coverage.SyntaxOptimizedPrint
import Midfall.Compiler.Coverage.SyntaxOptimized
import Midfall.Compiler.Coverage.SyntaxMapEmpty
import Midfall.Compiler.Coverage.SyntaxExcludeBody
import Midfall.Compiler.Coverage.SyntaxEvalText
import Midfall.Compiler.Coverage.SyntaxEvalSpelled
import Midfall.Compiler.Coverage.SyntaxEvalScope
import Midfall.Compiler.Coverage.SyntaxEvalRows
import Midfall.Compiler.Coverage.SyntaxEvalRead
import Midfall.Compiler.Coverage.SyntaxEvalPost
import Midfall.Compiler.Coverage.SyntaxEvalOpening
import Midfall.Compiler.Coverage.SyntaxEvalLayout
import Midfall.Compiler.Coverage.SyntaxEvalInline
import Midfall.Compiler.Coverage.SyntaxEvalGuard
import Midfall.Compiler.Coverage.SyntaxEvalCert
import Midfall.Compiler.Coverage.SyntaxEvalBounds
import Midfall.Compiler.Coverage.SyntaxCallerScope
import Midfall.Compiler.Coverage.SyntaxCaller
import Midfall.Compiler.Coverage.SyntaxArms
import Midfall.Compiler.Coverage.SyntaxAgree
import Midfall.Compiler.Coverage.Rotation.Roots
import Midfall.Compiler.Coverage.Rotation.Repeat
import Midfall.Compiler.Coverage.Rotation.Profile
import Midfall.Compiler.Coverage.Rotation.Image
import Midfall.Compiler.Coverage.Rotation.Examples
import Midfall.Compiler.Coverage.Rotation.Envelope
import Midfall.Compiler.Coverage.Legacy.Transport
import Midfall.Compiler.Coverage.Legacy.Sample
import Midfall.Compiler.Coverage.Legacy.Recover
import Midfall.Compiler.Coverage.Legacy.Pin
import Midfall.Compiler.Coverage.Legacy.Layout
import Midfall.Compiler.Coverage.Legacy.Key
import Midfall.Compiler.Coverage.Legacy.Bounds
import Midfall.Compiler.Coverage.Legacy.Active
import Midfall.Compiler.Coverage.Flow.PcsSimWalkStart
import Midfall.Compiler.Coverage.Flow.PcsSimWalkPlace
import Midfall.Compiler.Coverage.Flow.PcsSimWalkDone
import Midfall.Compiler.Coverage.Flow.PcsSimWalkBoth
import Midfall.Compiler.Coverage.Flow.PcsSimWalkAdvance
import Midfall.Compiler.Coverage.Flow.PcsSimSeries
import Midfall.Compiler.Coverage.Flow.PcsSimReach
import Midfall.Compiler.Coverage.Flow.PcsSimRaw
import Midfall.Compiler.Coverage.Flow.PcsSimPrimitives
import Midfall.Compiler.Coverage.Flow.PcsSimPowerState
import Midfall.Compiler.Coverage.Flow.PcsSimPowerDone
import Midfall.Compiler.Coverage.Flow.PcsSimPowerBody
import Midfall.Compiler.Coverage.Flow.PcsSimNames
import Midfall.Compiler.Coverage.Flow.PcsSimMemory
import Midfall.Compiler.Coverage.Flow.PcsSimMasks
import Midfall.Compiler.Coverage.Flow.PcsSimLiterals
import Midfall.Compiler.Coverage.Flow.PcsSimInputs
import Midfall.Compiler.Coverage.Flow.PcsSimFootprint
import Midfall.Compiler.Coverage.Flow.PcsSimFields
import Midfall.Compiler.Coverage.Flow.PcsSimEvalTable
import Midfall.Compiler.Coverage.Flow.PcsSimEvalStraight
import Midfall.Compiler.Coverage.Flow.PcsSimEvalStage
import Midfall.Compiler.Coverage.Flow.PcsSimEvalSave
import Midfall.Compiler.Coverage.Flow.PcsSimEvalRolled
import Midfall.Compiler.Coverage.Flow.PcsSimEvalRegisters
import Midfall.Compiler.Coverage.Flow.PcsSimEvalOffsets
import Midfall.Compiler.Coverage.Flow.PcsSimEvalMatrix
import Midfall.Compiler.Coverage.Flow.PcsSimEvalLoop
import Midfall.Compiler.Coverage.Flow.PcsSimEvalFold
import Midfall.Compiler.Coverage.Flow.PcsSimEvalDone
import Midfall.Compiler.Coverage.Flow.PcsSimEvalCursor
import Midfall.Compiler.Coverage.Flow.PcsSimEvalCells
import Midfall.Compiler.Coverage.Flow.PcsSimEnumerate
import Midfall.Compiler.Coverage.Flow.PcsSimControl
import Midfall.Compiler.Coverage.External.Source
import Midfall.Compiler.Evaluator.Template
import Midfall.Compiler.Coverage.Vm.Span
import Midfall.Compiler.Coverage.Vm.Surface
import Midfall.Compiler.Coverage.Vm.Store
import Midfall.Compiler.Coverage.Vm.Shadow
import Midfall.Compiler.Coverage.Vm.RuntimeToken
import Midfall.Compiler.Coverage.Vm.RuntimeSwitch
import Midfall.Compiler.Coverage.Vm.RuntimeSelect
import Midfall.Compiler.Coverage.Vm.RuntimeLayout
import Midfall.Compiler.Coverage.Vm.RuntimeFront
import Midfall.Compiler.Coverage.Vm.RuntimeDecode
import Midfall.Compiler.Coverage.Vm.RuntimeConstants
import Midfall.Compiler.Coverage.Vm.RuntimeBody
import Midfall.Compiler.Coverage.Vm.RuntimeArms
import Midfall.Compiler.Coverage.Vm.RuntimeArithmetic
import Midfall.Compiler.Coverage.Vm.RuntimeActions
import Midfall.Compiler.Coverage.Vm.RuntimeAccess
import Midfall.Compiler.Coverage.Vm.Room
import Midfall.Compiler.Coverage.Vm.Pieces
import Midfall.Compiler.Coverage.Vm.NatWord
import Midfall.Compiler.Coverage.Vm.LiteralRun
import Midfall.Compiler.Coverage.Vm.LiteralInputs
import Midfall.Compiler.Coverage.Vm.Fetch
import Midfall.Compiler.Coverage.Vm.ByteRead
import Midfall.Compiler.Coverage.SyntaxSpanLines
import Midfall.Compiler.Coverage.SyntaxQvmTyped
import Midfall.Compiler.Coverage.SyntaxQvmTokens
import Midfall.Compiler.Coverage.SyntaxQvmSetup
import Midfall.Compiler.Coverage.SyntaxQvmSelect
import Midfall.Compiler.Coverage.SyntaxQvmPrinted
import Midfall.Compiler.Coverage.SyntaxQvmPrepare
import Midfall.Compiler.Coverage.SyntaxQvmParsed
import Midfall.Compiler.Coverage.SyntaxQvmOff
import Midfall.Compiler.Coverage.SyntaxQvmMem
import Midfall.Compiler.Coverage.SyntaxQvmFinish
import Midfall.Compiler.Coverage.SyntaxQvmEnv
import Midfall.Compiler.Coverage.SyntaxQvmEnd
import Midfall.Compiler.Coverage.SyntaxQvmDispatch
import Midfall.Compiler.Coverage.SyntaxQvmCases
import Midfall.Compiler.Coverage.SyntaxQvmCallbacks
import Midfall.Compiler.Coverage.SyntaxQvmBranch
import Midfall.Compiler.Coverage.SyntaxQvmArms
import Midfall.Compiler.Coverage.SyntaxMapUse
import Midfall.Compiler.Coverage.SyntaxMapRaw
import Midfall.Compiler.Coverage.SyntaxMapLine
import Midfall.Compiler.Coverage.SyntaxExcluded
import Midfall.Compiler.Coverage.SyntaxCompactConstants
import Midfall.Compiler.Coverage.Flow.PcsTyping
import Midfall.Compiler.Coverage.Flow.PcsTypeWalk
import Midfall.Compiler.Coverage.Flow.PcsTypeValue
import Midfall.Compiler.Coverage.Flow.PcsTypeTerms
import Midfall.Compiler.Coverage.Flow.PcsTypeSweep
import Midfall.Compiler.Coverage.Flow.PcsTypeStep
import Midfall.Compiler.Coverage.Flow.PcsTypeRotations
import Midfall.Compiler.Coverage.Flow.PcsTypeRolling
import Midfall.Compiler.Coverage.Flow.PcsTypePowers
import Midfall.Compiler.Coverage.Flow.PcsTypePairing
import Midfall.Compiler.Coverage.Flow.PcsTypeMsm
import Midfall.Compiler.Coverage.Flow.PcsTypeInverse
import Midfall.Compiler.Coverage.Flow.PcsTypeInterpolation
import Midfall.Compiler.Coverage.Flow.PcsTypeHorner
import Midfall.Compiler.Coverage.Flow.PcsTypeGroups
import Midfall.Compiler.Coverage.Flow.PcsTypeFold
import Midfall.Compiler.Coverage.Flow.PcsTypeFinal
import Midfall.Compiler.Coverage.Flow.PcsTypeExpr
import Midfall.Compiler.Coverage.Flow.PcsTypeExpansion
import Midfall.Compiler.Coverage.Flow.PcsTypeEvaluation
import Midfall.Compiler.Coverage.Flow.PcsTypeChallenge
import Midfall.Compiler.Coverage.Flow.PcsTypeBatch
import Midfall.Compiler.Coverage.Flow.PcsTypeBasis
import Midfall.Compiler.Coverage.Flow.PcsSimWrites
import Midfall.Compiler.Coverage.Flow.PcsSimVars
import Midfall.Compiler.Coverage.Flow.PcsSimTable
import Midfall.Compiler.Coverage.Flow.PcsSimState
import Midfall.Compiler.Coverage.Flow.PcsSimSequence
import Midfall.Compiler.Coverage.Flow.PcsSimRead
import Midfall.Compiler.Coverage.Flow.PcsSimOperators
import Midfall.Compiler.Coverage.Flow.PcsSimLoop
import Midfall.Compiler.Coverage.Flow.PcsSimLocals
import Midfall.Compiler.Coverage.Flow.PcsSimLoad
import Midfall.Compiler.Coverage.Flow.PcsSimIteration
import Midfall.Compiler.Coverage.Flow.PcsSimCopy
import Midfall.Compiler.Coverage.Flow.PcsSimCallAccess
import Midfall.Compiler.Coverage.Flow.PcsSimCall
import Midfall.Compiler.Coverage.Flow.PcsSimBlocks
import Midfall.Compiler.Coverage.Flow.PcsSimArithmetic
import Midfall.Compiler.Coverage.Flow.PcsCodeEvaluation
import Midfall.Compiler.Coverage.External.Validate
import Midfall.Compiler.Coverage.External.Shadow
import Midfall.Compiler.Coverage.External.Select
import Midfall.Compiler.Coverage.External.Region
import Midfall.Compiler.Coverage.External.Progress
import Midfall.Compiler.Coverage.External.Ports
import Midfall.Compiler.Coverage.External.Links
import Midfall.Compiler.Coverage.External.Independence
import Midfall.Compiler.Coverage.External.Caller
import Midfall.Compiler.Coverage.External.Bytes
import Midfall.Compiler.Coverage.External.Arrange
import Midfall.Compiler.Coverage.Assembly
import Midfall.Compiler.Coverage.Abstraction.Read
import Midfall.Compiler.Coverage.Abstraction.Program
import Midfall.Compiler.Coverage.Abstraction.Power
import Midfall.Compiler.Coverage.Abstraction.Frame
import Midfall.Compiler.Coverage.Abstraction.Expr
import Midfall.Compiler.Coverage.Abstraction.Control
import Midfall.Compiler.Coverage.Abstraction.Atomic
import Midfall.Compiler.Coverage.Vm.Weighted
import Midfall.Compiler.Coverage.Vm.Steps
import Midfall.Compiler.Coverage.Vm.Sparse
import Midfall.Compiler.Coverage.Vm.Represent
import Midfall.Compiler.Coverage.Vm.LiteralImage
import Midfall.Compiler.Coverage.Vm.LiteralChecks
import Midfall.Compiler.Coverage.Vm.Literal
import Midfall.Compiler.Coverage.Vm.Eval
import Midfall.Compiler.Coverage.Vm.Control
import Midfall.Compiler.Coverage.Vm.CellsRun
import Midfall.Compiler.Coverage.SyntaxWeave
import Midfall.Compiler.Coverage.SyntaxSpanRuns
import Midfall.Compiler.Coverage.SyntaxSpan
import Midfall.Compiler.Coverage.SyntaxQvmUsage
import Midfall.Compiler.Coverage.SyntaxQvmSurface
import Midfall.Compiler.Coverage.SyntaxQvmStart
import Midfall.Compiler.Coverage.SyntaxQvmSplit
import Midfall.Compiler.Coverage.SyntaxProject
import Midfall.Compiler.Coverage.SyntaxLiteralDirect
import Midfall.Compiler.Coverage.Flow.PcsTypeNames
import Midfall.Compiler.Coverage.Flow.PcsReady
import Midfall.Compiler.Coverage.Flow.PcsReadWords
import Midfall.Compiler.Coverage.Flow.PcsReadQuery
import Midfall.Compiler.Coverage.Flow.PcsReadPoint
import Midfall.Compiler.Coverage.Flow.PcsReadOrigin
import Midfall.Compiler.Coverage.Flow.PcsReadDomain
import Midfall.Compiler.Coverage.Flow.PcsPrinted
import Midfall.Compiler.Coverage.Flow.PcsPrintX4
import Midfall.Compiler.Coverage.Flow.PcsPrintWrite
import Midfall.Compiler.Coverage.Flow.PcsPrintLimb
import Midfall.Compiler.Coverage.Flow.PcsPrintGroups
import Midfall.Compiler.Coverage.Flow.PcsPrintFinal
import Midfall.Compiler.Coverage.Ending.Safe
import Midfall.Compiler.Coverage.Ending.Position
import Midfall.Compiler.Coverage.Ending.Pins
import Midfall.Compiler.Coverage.Ending.Last
import Midfall.Compiler.Coverage.Ending.Guard
import Midfall.Compiler.Coverage.Ending.Decode
import Midfall.Compiler.Coverage.Ending.Batch
import Midfall.Compiler.CallbackWeighted
import Midfall.Compiler.CallbackDirect
import Midfall.Compiler.Coverage.Vm.Order
import Midfall.Compiler.Coverage.SyntaxPoint
import Midfall.Compiler.Coverage.Relative.Plan
import Midfall.Compiler.Coverage.Relative.Generate
import Midfall.Compiler.Coverage.Flow.PcsPrintMsm
import Midfall.Compiler.Coverage.Vm.Tree
import Midfall.Compiler.Coverage.Vm.TrashBound
import Midfall.Compiler.Coverage.Vm.Transitions
import Midfall.Compiler.Coverage.Vm.Suitability
import Midfall.Compiler.Coverage.Vm.Responses
import Midfall.Compiler.Coverage.Vm.Resolve
import Midfall.Compiler.Coverage.Vm.Replies
import Midfall.Compiler.Coverage.Vm.Products
import Midfall.Compiler.Coverage.Vm.Planning
import Midfall.Compiler.Coverage.Vm.Physical
import Midfall.Compiler.Coverage.Vm.Overall
import Midfall.Compiler.Coverage.Vm.Guarded
import Midfall.Compiler.Coverage.Vm.Groups
import Midfall.Compiler.Coverage.Vm.Good
import Midfall.Compiler.Coverage.Vm.Geometry
import Midfall.Compiler.Coverage.Vm.Finalize
import Midfall.Compiler.Coverage.Vm.Evaluator
import Midfall.Compiler.Coverage.Vm.Engine
import Midfall.Compiler.Coverage.Vm.Depth
import Midfall.Compiler.Coverage.Vm.Denominators
import Midfall.Compiler.Coverage.Vm.Check
import Midfall.Compiler.Coverage.Vm.Cells
import Midfall.Compiler.Coverage.Vm.Callbacks
import Midfall.Compiler.Coverage.Vm.Algebra
import Midfall.Compiler.Coverage.SyntaxWrites
import Midfall.Compiler.Coverage.SyntaxWriteLines
import Midfall.Compiler.Coverage.SyntaxTrees
import Midfall.Compiler.Coverage.SyntaxRawBlock
import Midfall.Compiler.Coverage.SyntaxQvm
import Midfall.Compiler.Coverage.SyntaxPrinted
import Midfall.Compiler.Coverage.SyntaxPrintStmt
import Midfall.Compiler.Coverage.SyntaxPrintRegion
import Midfall.Compiler.Coverage.SyntaxPrintExpr
import Midfall.Compiler.Coverage.SyntaxPrintChoice
import Midfall.Compiler.Coverage.SyntaxPreamble
import Midfall.Compiler.Coverage.SyntaxOuter
import Midfall.Compiler.Coverage.SyntaxNoHelpers
import Midfall.Compiler.Coverage.SyntaxLoadScope
import Midfall.Compiler.Coverage.SyntaxLoadProjection
import Midfall.Compiler.Coverage.SyntaxLoad
import Midfall.Compiler.Coverage.SyntaxIndent
import Midfall.Compiler.Coverage.SyntaxHash
import Midfall.Compiler.Coverage.SyntaxGuards
import Midfall.Compiler.Coverage.SyntaxFrame
import Midfall.Compiler.Coverage.Placement
import Midfall.Compiler.Coverage.Pcs.Track
import Midfall.Compiler.Coverage.Pcs.Stage
import Midfall.Compiler.Coverage.Pcs.RowCode
import Midfall.Compiler.Coverage.Pcs.RotationMem
import Midfall.Compiler.Coverage.Pcs.Render
import Midfall.Compiler.Coverage.Pcs.Reach
import Midfall.Compiler.Coverage.Pcs.PassCode
import Midfall.Compiler.Coverage.Pcs.Msm
import Midfall.Compiler.Coverage.Pcs.Materialize
import Midfall.Compiler.Coverage.Pcs.Kept
import Midfall.Compiler.Coverage.Pcs.Interpolation
import Midfall.Compiler.Coverage.Pcs.Emit
import Midfall.Compiler.Coverage.Pcs.Cursor
import Midfall.Compiler.Coverage.Pcs.Complete
import Midfall.Compiler.Coverage.Pcs.Absorption
import Midfall.Compiler.Coverage.Payload.Wire
import Midfall.Compiler.Coverage.Payload.Storage
import Midfall.Compiler.Coverage.Payload.Limbs
import Midfall.Compiler.Coverage.Payload.Header
import Midfall.Compiler.Coverage.Payload.Gtwo
import Midfall.Compiler.Coverage.Payload.Ground
import Midfall.Compiler.Coverage.Payload.Core
import Midfall.Compiler.Coverage.Payload.Bound
import Midfall.Compiler.Coverage.Payload.Agrees
import Midfall.Compiler.Coverage.Flow.PcsWalkBounds
import Midfall.Compiler.Coverage.Flow.PcsValid
import Midfall.Compiler.Coverage.Flow.PcsSpelling
import Midfall.Compiler.Coverage.Flow.PcsSigned
import Midfall.Compiler.Coverage.Flow.PcsSelection
import Midfall.Compiler.Coverage.Flow.PcsRotations
import Midfall.Compiler.Coverage.Flow.PcsRemap
import Midfall.Compiler.Coverage.Flow.PcsProgram
import Midfall.Compiler.Coverage.Flow.PcsProduct
import Midfall.Compiler.Coverage.Flow.PcsPrintWalk
import Midfall.Compiler.Coverage.Flow.PcsPrintSlot
import Midfall.Compiler.Coverage.Flow.PcsPrintSet
import Midfall.Compiler.Coverage.Flow.PcsPrintRolled
import Midfall.Compiler.Coverage.Flow.PcsPrintPtr
import Midfall.Compiler.Coverage.Flow.PcsPrintPowers
import Midfall.Compiler.Coverage.Flow.PcsPrintPair
import Midfall.Compiler.Coverage.Flow.PcsPrintInverse
import Midfall.Compiler.Coverage.Flow.PcsPrintInterpolation
import Midfall.Compiler.Coverage.Flow.PcsPrintHorner
import Midfall.Compiler.Coverage.Flow.PcsPrintEvaluation
import Midfall.Compiler.Coverage.Flow.PcsPrintBasis
import Midfall.Compiler.Coverage.Flow.PcsNames
import Midfall.Compiler.Coverage.Flow.PcsMatrix
import Midfall.Compiler.Coverage.Flow.PcsCodeTrace
import Midfall.Compiler.Coverage.Flow.PcsCodePass
import Midfall.Compiler.Coverage.Flow.PcsCodeInterpolation
import Midfall.Compiler.Coverage.Flow.PcsCodeCursor
import Midfall.Compiler.Coverage.Flow.PcsCodeBlocks
import Midfall.Compiler.Coverage.Flow.PcsBuckets
import Midfall.Compiler.Coverage.Flow.PcsBraces
import Midfall.Compiler.Coverage.Arena.Weave
import Midfall.Compiler.Coverage.Arena.Memory
import Midfall.Compiler.Callback
import Midfall.Compiler.Budget
import Midfall.Compiler.Descriptor
import Midfall.Compiler.Coverage.Vm.Trash
import Midfall.Compiler.Coverage.Vm.Sources
import Midfall.Compiler.Coverage.Vm.Shared
import Midfall.Compiler.Coverage.Vm.Settings
import Midfall.Compiler.Coverage.Vm.Scratch
import Midfall.Compiler.Coverage.Vm.Run
import Midfall.Compiler.Coverage.Vm.Range
import Midfall.Compiler.Coverage.Vm.Placement
import Midfall.Compiler.Coverage.Vm.Permutation
import Midfall.Compiler.Coverage.Vm.NewRel
import Midfall.Compiler.Coverage.Vm.Materialize
import Midfall.Compiler.Coverage.Vm.Lookup
import Midfall.Compiler.Coverage.Vm.Fusion
import Midfall.Compiler.Coverage.Vm.Family
import Midfall.Compiler.Coverage.Vm.Compress
import Midfall.Compiler.Coverage.Vm.Compact
import Midfall.Compiler.Coverage.Vm.Blocks
import Midfall.Compiler.Coverage.Vm.Before
import Midfall.Compiler.Coverage.Vm.Assembly
import Midfall.Compiler.Coverage.Vm.Artifact
import Midfall.Compiler.Coverage.Vm.Address
import Midfall.Compiler.Coverage.SyntaxVariables
import Midfall.Compiler.Coverage.SyntaxTemplate
import Midfall.Compiler.Coverage.SyntaxSwitch
import Midfall.Compiler.Coverage.SyntaxSupply
import Midfall.Compiler.Coverage.SyntaxSteps
import Midfall.Compiler.Coverage.SyntaxSmokeScope
import Midfall.Compiler.Coverage.SyntaxShape
import Midfall.Compiler.Coverage.SyntaxScan
import Midfall.Compiler.Coverage.SyntaxRead
import Midfall.Compiler.Coverage.SyntaxProof
import Midfall.Compiler.Coverage.SyntaxPcsRegion
import Midfall.Compiler.Coverage.SyntaxOps
import Midfall.Compiler.Coverage.SyntaxLoops
import Midfall.Compiler.Coverage.SyntaxLine
import Midfall.Compiler.Coverage.SyntaxHelperScope
import Midfall.Compiler.Coverage.SyntaxExprs
import Midfall.Compiler.Coverage.SyntaxChunks
import Midfall.Compiler.Coverage.SyntaxBudget
import Midfall.Compiler.Coverage.SyntaxAct
import Midfall.Compiler.Coverage.SyntaxAccess
import Midfall.Compiler.Coverage.Schedule.Visitor
import Midfall.Compiler.Coverage.Schedule.Gates
import Midfall.Compiler.Coverage.Schedule.Build
import Midfall.Compiler.Coverage.Pcs.Sizing
import Midfall.Compiler.Coverage.Flow.PcsZRows
import Midfall.Compiler.Coverage.Flow.PcsZOrder
import Midfall.Compiler.Coverage.Flow.PcsWrites
import Midfall.Compiler.Coverage.Flow.PcsWidth
import Midfall.Compiler.Coverage.Flow.PcsValues
import Midfall.Compiler.Coverage.Flow.PcsTrash
import Midfall.Compiler.Coverage.Flow.PcsTags
import Midfall.Compiler.Coverage.Flow.PcsSort
import Midfall.Compiler.Coverage.Flow.PcsSigma
import Midfall.Compiler.Coverage.Flow.PcsSecond
import Midfall.Compiler.Coverage.Flow.PcsRetrieval
import Midfall.Compiler.Coverage.Flow.PcsQueries
import Midfall.Compiler.Coverage.Flow.PcsPairs
import Midfall.Compiler.Coverage.Flow.PcsMultiple
import Midfall.Compiler.Coverage.Flow.PcsLookups
import Midfall.Compiler.Coverage.Flow.PcsLookupOrder
import Midfall.Compiler.Coverage.Flow.PcsLocate
import Midfall.Compiler.Coverage.Flow.PcsFirst
import Midfall.Compiler.Coverage.Flow.PcsDecisions
import Midfall.Compiler.Coverage.Flow.PcsCommitRows
import Midfall.Compiler.Coverage.Flow.PcsAligned
import Midfall.Compiler.Coverage.Arena.Windows
import Midfall.Compiler.Coverage.Arena.Validate
import Midfall.Compiler.Coverage.Arena.Slice
import Midfall.Compiler.Coverage.Arena.Regions
import Midfall.Compiler.Coverage.Arena.Model
import Midfall.Compiler.Coverage.Arena.High
import Midfall.Compiler.Coverage.Arena.Front
import Midfall.Compiler.Coverage.Arena.Ceiling
import Midfall.Compiler.Coverage.Arena.Blocks
import Midfall.Compiler.Spill
import Midfall.Compiler.Coverage.Vm.Walk
import Midfall.Compiler.Coverage.Vm.Tick
import Midfall.Compiler.Coverage.Vm.Table
import Midfall.Compiler.Coverage.Vm.Stack
import Midfall.Compiler.Coverage.Vm.Scaled
import Midfall.Compiler.Coverage.Vm.ReferenceStep
import Midfall.Compiler.Coverage.Vm.ReferencePacket
import Midfall.Compiler.Coverage.Vm.ReferenceMemory
import Midfall.Compiler.Coverage.Vm.ReferenceLoop
import Midfall.Compiler.Coverage.Vm.ReferenceCheck
import Midfall.Compiler.Coverage.Vm.ReferenceBody
import Midfall.Compiler.Coverage.Vm.Parallel
import Midfall.Compiler.Coverage.Vm.Opcode
import Midfall.Compiler.Coverage.Vm.Model
import Midfall.Compiler.Coverage.Vm.Lowered
import Midfall.Compiler.Coverage.Vm.Leaf
import Midfall.Compiler.Coverage.Vm.Invariant
import Midfall.Compiler.Coverage.Vm.Generate
import Midfall.Compiler.Coverage.Vm.Context
import Midfall.Compiler.Coverage.Vm.Basic
import Midfall.Compiler.Coverage.Vm.Access
import Midfall.Compiler.Coverage.Vm.Accepted
import Midfall.Compiler.Coverage.SyntaxTyping
import Midfall.Compiler.Coverage.SyntaxSpace
import Midfall.Compiler.Coverage.SyntaxSmokeText
import Midfall.Compiler.Coverage.SyntaxSmokeInline
import Midfall.Compiler.Coverage.SyntaxSmokeFront
import Midfall.Compiler.Coverage.SyntaxSmokeCuts
import Midfall.Compiler.Coverage.SyntaxSmoke
import Midfall.Compiler.Coverage.SyntaxRuns
import Midfall.Compiler.Coverage.SyntaxPcsRender
import Midfall.Compiler.Coverage.SyntaxPcs
import Midfall.Compiler.Coverage.SyntaxNotice
import Midfall.Compiler.Coverage.SyntaxHelpers
import Midfall.Compiler.Coverage.SyntaxFence
import Midfall.Compiler.Coverage.SyntaxExit
import Midfall.Compiler.Coverage.SyntaxEnvelope
import Midfall.Compiler.Coverage.SyntaxDeploy
import Midfall.Compiler.Coverage.SyntaxCommon
import Midfall.Compiler.Coverage.SyntaxCarry
import Midfall.Compiler.Coverage.Pcs.Requirements
import Midfall.Compiler.Coverage.Pcs.Place
import Midfall.Compiler.Coverage.Pcs.Permutation
import Midfall.Compiler.Coverage.Pcs.Pairs
import Midfall.Compiler.Coverage.Pcs.Packing
import Midfall.Compiler.Coverage.Pcs.Norms
import Midfall.Compiler.Coverage.Pcs.Indexed
import Midfall.Compiler.Coverage.Pcs.Catalog
import Midfall.Compiler.Coverage.Pcs.Buckets
import Midfall.Compiler.Coverage.Flow.SelectorOrder
import Midfall.Compiler.Coverage.Flow.SelectorGates
import Midfall.Compiler.Coverage.Flow.PcsSource
import Midfall.Compiler.Coverage.Flow.PcsIndex
import Midfall.Compiler.Coverage.Flow.PcsFixed
import Midfall.Compiler.Coverage.Flow.PcsEvaluations
import Midfall.Compiler.Coverage.Flow.PcsBounds
import Midfall.Compiler.Coverage.Flow.PcsAdvice
import Midfall.Compiler.Coverage.Flow.PcsAddresses
import Midfall.Compiler.Coverage.Flow.GuardTotal
import Midfall.Compiler.Coverage.Flow.GuardReads
import Midfall.Compiler.Coverage.Flow.GuardPermutation
import Midfall.Compiler.Coverage.Flow.GuardLookup
import Midfall.Compiler.Coverage.Flow.GuardColumns
import Midfall.Compiler.Coverage.Flow.GuardChunks
import Midfall.Compiler.Coverage.Flow.BindWords
import Midfall.Compiler.Coverage.Flow.BindStream
import Midfall.Compiler.Coverage.Flow.BindRestrict
import Midfall.Compiler.Coverage.Flow.BindQueries
import Midfall.Compiler.Coverage.Flow.BindInputs
import Midfall.Compiler.Coverage.Flow.BindCheck
import Midfall.Compiler.Coverage.Flow.BindCells
import Midfall.Compiler.Coverage.Flow.BindAddress
import Midfall.Compiler.Coverage.Flow.Assemble
import Midfall.Compiler.Opening.Active
import Midfall.Compiler.Coverage.Vm.Validated
import Midfall.Compiler.Coverage.Vm.Stream
import Midfall.Compiler.Coverage.Vm.Rebase
import Midfall.Compiler.Coverage.Vm.Packet
import Midfall.Compiler.Coverage.Vm.Expression
import Midfall.Compiler.Coverage.Vm.Evidence
import Midfall.Compiler.Coverage.Vm.Candidate
import Midfall.Compiler.Coverage.Vm.Bounds
import Midfall.Compiler.Coverage.Vm.Body
import Midfall.Compiler.Coverage.Vm.Arity
import Midfall.Compiler.Coverage.SyntaxWidth
import Midfall.Compiler.Coverage.SyntaxStart
import Midfall.Compiler.Coverage.SyntaxPinned
import Midfall.Compiler.Coverage.SyntaxPackage
import Midfall.Compiler.Coverage.SyntaxNames
import Midfall.Compiler.Coverage.SyntaxBases
import Midfall.Compiler.Coverage.SyntaxAnchors
import Midfall.Compiler.Coverage.SitesV1
import Midfall.Compiler.Coverage.Pcs.NativeWidth
import Midfall.Compiler.Coverage.Pcs.NativeCounts
import Midfall.Compiler.Coverage.Flow.Return
import Midfall.Compiler.Coverage.Flow.Middle
import Midfall.Compiler.Coverage.Flow.BindRange
import Midfall.Compiler.Coverage.Flow.BindImage
import Midfall.Compiler.ArithmeticPlan
import Midfall.Compiler.ArithmeticEvidence
import Midfall.Compiler.Coverage.Vm.Visit
import Midfall.Compiler.Coverage.Vm.Sizes
import Midfall.Compiler.Coverage.Vm.Selection
import Midfall.Compiler.Coverage.Vm.Schedule
import Midfall.Compiler.Coverage.Vm.Reflexive
import Midfall.Compiler.Coverage.Vm.Package
import Midfall.Compiler.Coverage.Vm.Operands
import Midfall.Compiler.Coverage.Vm.Names
import Midfall.Compiler.Coverage.Vm.Manifest
import Midfall.Compiler.Coverage.Vm.Link
import Midfall.Compiler.Coverage.Vm.Labels
import Midfall.Compiler.Coverage.Vm.Identity
import Midfall.Compiler.Coverage.Vm.DiagnosticProfile
import Midfall.Compiler.Coverage.Vm.Decode
import Midfall.Compiler.Coverage.Vm.Atoms
import Midfall.Compiler.Coverage.Vm.Arrange
import Midfall.Compiler.Coverage.SyntaxValue
import Midfall.Compiler.Coverage.SyntaxUpper
import Midfall.Compiler.Coverage.SyntaxSection
import Midfall.Compiler.Coverage.SyntaxRows
import Midfall.Compiler.Coverage.SyntaxRender
import Midfall.Compiler.Coverage.SyntaxPrefix
import Midfall.Compiler.Coverage.SyntaxPlan
import Midfall.Compiler.Coverage.SyntaxLayout
import Midfall.Compiler.Coverage.SyntaxKeyText
import Midfall.Compiler.Coverage.SyntaxKeyScope
import Midfall.Compiler.Coverage.SyntaxKeyLines
import Midfall.Compiler.Coverage.SyntaxKeyCells
import Midfall.Compiler.Coverage.SyntaxKey
import Midfall.Compiler.Coverage.SyntaxJoin
import Midfall.Compiler.Coverage.SyntaxFits
import Midfall.Compiler.Coverage.SyntaxExtra
import Midfall.Compiler.Coverage.SyntaxEnding
import Midfall.Compiler.Coverage.SyntaxColumns
import Midfall.Compiler.Coverage.SyntaxBounds
import Midfall.Compiler.Coverage.SyntaxAssembly
import Midfall.Compiler.Coverage.Pcs.ZRot
import Midfall.Compiler.Coverage.Pcs.ZOrder
import Midfall.Compiler.Coverage.Pcs.ZKeys
import Midfall.Compiler.Coverage.Pcs.ZBlock
import Midfall.Compiler.Coverage.Pcs.Unique
import Midfall.Compiler.Coverage.Pcs.Structured
import Midfall.Compiler.Coverage.Pcs.Shadow
import Midfall.Compiler.Coverage.Pcs.Separation
import Midfall.Compiler.Coverage.Pcs.Segments
import Midfall.Compiler.Coverage.Pcs.ScanStep
import Midfall.Compiler.Coverage.Pcs.ScanState
import Midfall.Compiler.Coverage.Pcs.Reservation
import Midfall.Compiler.Coverage.Pcs.Ref
import Midfall.Compiler.Coverage.Pcs.Project
import Midfall.Compiler.Coverage.Pcs.Presence
import Midfall.Compiler.Coverage.Pcs.OpenRefs
import Midfall.Compiler.Coverage.Pcs.NativeOrder
import Midfall.Compiler.Coverage.Pcs.Guard
import Midfall.Compiler.Coverage.Pcs.Facts
import Midfall.Compiler.Coverage.Pcs.Columns
import Midfall.Compiler.Coverage.Pcs.Banks
import Midfall.Compiler.Coverage.Pcs.Assert
import Midfall.Compiler.Coverage.Pcs.Answer
import Midfall.Compiler.Coverage.Flow.WeightLimits
import Midfall.Compiler.Coverage.Flow.WeightCode
import Midfall.Compiler.Coverage.Flow.Transcript
import Midfall.Compiler.Coverage.Flow.Table
import Midfall.Compiler.Coverage.Flow.Survive
import Midfall.Compiler.Coverage.Flow.Shape
import Midfall.Compiler.Coverage.Flow.Scratch
import Midfall.Compiler.Coverage.Flow.Raw
import Midfall.Compiler.Coverage.Flow.Projection
import Midfall.Compiler.Coverage.Flow.Model
import Midfall.Compiler.Coverage.Flow.Literals
import Midfall.Compiler.Coverage.Flow.Helpers
import Midfall.Compiler.Coverage.Flow.Fragments
import Midfall.Compiler.Coverage.Flow.Closing
import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.WriteZ
import Midfall.Compiler.Coverage.WriteResult
import Midfall.Compiler.Coverage.WriteRange
import Midfall.Compiler.Coverage.WriteQueries
import Midfall.Compiler.Coverage.WriteMap
import Midfall.Compiler.Coverage.WriteLookup
import Midfall.Compiler.Coverage.Write
import Midfall.Compiler.Coverage.Vm.Valid
import Midfall.Compiler.Coverage.Vm.Typed
import Midfall.Compiler.Coverage.Vm.SelectorPlan
import Midfall.Compiler.Coverage.Vm.Rows
import Midfall.Compiler.Coverage.Vm.Ready
import Midfall.Compiler.Coverage.Vm.Reads
import Midfall.Compiler.Coverage.Vm.Positions
import Midfall.Compiler.Coverage.Vm.Index
import Midfall.Compiler.Coverage.Vm.Frame
import Midfall.Compiler.Coverage.Vm.Differences
import Midfall.Compiler.Coverage.VkSymbolic
import Midfall.Compiler.Coverage.VkRelative
import Midfall.Compiler.Coverage.VkQvm
import Midfall.Compiler.Coverage.VkOperand
import Midfall.Compiler.Coverage.VkImage
import Midfall.Compiler.Coverage.VkFrozen
import Midfall.Compiler.Coverage.VkBounds
import Midfall.Compiler.Coverage.Stable
import Midfall.Compiler.Coverage.Pcs.Update
import Midfall.Compiler.Coverage.Pcs.Sort
import Midfall.Compiler.Coverage.Pcs.Rows
import Midfall.Compiler.Coverage.Pcs.Pass
import Midfall.Compiler.Coverage.Pcs.Lists
import Midfall.Compiler.Coverage.Pcs.Index
import Midfall.Compiler.Coverage.Pcs.First
import Midfall.Compiler.Coverage.Pcs.Concat
import Midfall.Compiler.Coverage.Pcs.Collect
import Midfall.Compiler.Coverage.Pcs.Align
import Midfall.Compiler.Coverage.MemoryFor
import Midfall.Compiler.Coverage.Flow.Site
import Midfall.Compiler.Coverage.Flow.Segment
import Midfall.Compiler.Coverage.Flow.Safety
import Midfall.Compiler.Coverage.Flow.Reserved
import Midfall.Compiler.Coverage.Flow.Public
import Midfall.Compiler.Coverage.Flow.Program
import Midfall.Compiler.Coverage.Flow.Path
import Midfall.Compiler.Coverage.Flow.Loop
import Midfall.Compiler.Coverage.Flow.Groups
import Midfall.Compiler.Coverage.Flow.G1
import Midfall.Compiler.Coverage.Flow.Frame
import Midfall.Compiler.Coverage.Flow.Fields
import Midfall.Compiler.Coverage.Flow.Ends
import Midfall.Compiler.Coverage.Flow.EcPoints
import Midfall.Compiler.Coverage.Flow.Draws
import Midfall.Compiler.Coverage.Flow.Distinct
import Midfall.Compiler.Coverage.Flow.Cells
import Midfall.Compiler.Coverage.Flow.Addresses
import Midfall.Compiler.Coverage.Filled
import Midfall.Compiler.Coverage.Data
import Midfall.Compiler.WidenedWitness.PoseidonReplay
import Midfall.Compiler.Coverage.VkTable
import Midfall.Compiler.Coverage.VkReserve
import Midfall.Compiler.Coverage.VkPack
import Midfall.Compiler.Coverage.VkFinalize
import Midfall.Compiler.Coverage.VkFill
import Midfall.Compiler.Coverage.VkExt
import Midfall.Compiler.Coverage.VkClasses
import Midfall.Compiler.Coverage.VkAdvertised
import Midfall.Compiler.Coverage.TranscriptSize
import Midfall.Compiler.Coverage.TakeSection
import Midfall.Compiler.Coverage.SyntaxWords
import Midfall.Compiler.Coverage.SyntaxNumbers
import Midfall.Compiler.Coverage.SyntaxFragments
import Midfall.Compiler.Coverage.SyntaxComment
import Midfall.Compiler.Coverage.Offsets
import Midfall.Compiler.Coverage.LookupSections
import Midfall.Compiler.Coverage.LimitsV1
import Midfall.Compiler.Coverage.Flow.Word
import Midfall.Compiler.Coverage.Flow.Runs
import Midfall.Compiler.Coverage.Flow.Effects
import Midfall.Compiler.Backend.Witness
import Midfall.Compiler.Backend.Poseidon.Calls
import Midfall.Compiler.Backend.ExampleRequest
import Midfall.Compiler.WidenedWitness.Replay
import Midfall.Compiler.WidenedWitness.PoseidonPublic
import Midfall.Compiler.WidenedWitness.PoseidonProfile
import Midfall.Compiler.WidenedWitness.PoseidonPinned
import Midfall.Compiler.WidenedWitness.G2
import Midfall.Compiler.Production.TestProfile
import Midfall.Compiler.Production.TestPair
import Midfall.Compiler.Production.Poseidon
import Midfall.Compiler.Production.Negative
import Midfall.Compiler.Production.Joint
import Midfall.Compiler.Production.Controls
import Midfall.Compiler.Production.Batch
import Midfall.Compiler.Coverage.VkLayout
import Midfall.Compiler.Coverage.VkHeader
import Midfall.Compiler.Coverage.VkFingerprint
import Midfall.Compiler.Coverage.VkEntries
import Midfall.Compiler.Coverage.VkDirect
import Midfall.Compiler.Coverage.VkConstants
import Midfall.Compiler.Coverage.VkCodec
import Midfall.Compiler.Coverage.VkBase
import Midfall.Compiler.Coverage.Validation
import Midfall.Compiler.Coverage.SyntaxHeader
import Midfall.Compiler.Coverage.Streams
import Midfall.Compiler.Coverage.StreamLength
import Midfall.Compiler.Coverage.Setup
import Midfall.Compiler.Coverage.ReceiptReports
import Midfall.Compiler.Coverage.ReceiptPreview
import Midfall.Compiler.Coverage.ReceiptPlan
import Midfall.Compiler.Coverage.ReceiptEntries
import Midfall.Compiler.Coverage.Receipt
import Midfall.Compiler.Coverage.ReadGroups
import Midfall.Compiler.Coverage.ProtocolBuild
import Midfall.Compiler.Coverage.Profile
import Midfall.Compiler.Coverage.Phases
import Midfall.Compiler.Coverage.PcsChecks
import Midfall.Compiler.Coverage.Metadata
import Midfall.Compiler.Coverage.MetaBounds
import Midfall.Compiler.Coverage.LowerStreams
import Midfall.Compiler.Coverage.EvalChecks
import Midfall.Compiler.Coverage.Chunks
import Midfall.Compiler.Coverage.BTree
import Midfall.Compiler.Backend.Poseidon.Verdict
import Midfall.Compiler.Backend.Poseidon.Table
import Midfall.Compiler.Backend.Poseidon.Setup
import Midfall.Compiler.Backend.Poseidon.Scalar
import Midfall.Compiler.Backend.Poseidon.Prepare
import Midfall.Compiler.Backend.Poseidon.Native
import Midfall.Compiler.Backend.Poseidon.Msm
import Midfall.Compiler.Backend.Poseidon.Memo
import Midfall.Compiler.Backend.Poseidon.Input
import Midfall.Compiler.Backend.Poseidon.Inner
import Midfall.Compiler.Backend.Poseidon.Evaluate
import Midfall.Compiler.Backend.Poseidon.Collapse
import Midfall.Compiler.Backend.Poseidon.Bytes
import Midfall.Compiler.CarriedExample.Sort
import Midfall.Compiler.CarriedExample.Profile
import Midfall.Compiler.WidenedWitness.Wire
import Midfall.Compiler.WidenedWitness.PoseidonWire
import Midfall.Compiler.WidenedWitness.PoseidonHash
import Midfall.Compiler.WidenedWitness.Hash
import Midfall.Compiler.WidenedWitness.Flat
import Midfall.Compiler.Production.Shared
import Midfall.Compiler.Production.Request
import Midfall.Compiler.Production.Report
import Midfall.Compiler.Production.Query
import Midfall.Compiler.Production.Downsize
import Midfall.Compiler.Production.Delivery
import Midfall.Compiler.Production.Codegen
import Midfall.Compiler.Delivery.Report
import Midfall.Compiler.Delivery.Receipt
import Midfall.Compiler.Delivery.Issue
import Midfall.Compiler.DeciderRequest.Oracle
import Midfall.Compiler.DeciderRequest.Deploy
import Midfall.Compiler.DeciderRequest.BootstrapRender
import Midfall.Compiler.DeciderRequest.BootstrapCode
import Midfall.Compiler.DeciderRequest.Bootstrap
import Midfall.Compiler.Decider.Certificate
import Midfall.Compiler.Coverage.Queries
import Midfall.Compiler.Coverage.Key
import Midfall.Compiler.Coverage.Expression
import Midfall.Compiler.Coverage.Domain
import Midfall.Compiler.Coverage.Direct
import Midfall.Compiler.Coverage.Dimensions
import Midfall.Compiler.Backend.Poseidon.Points
import Midfall.Compiler.Backend.Poseidon.KeyPoints
import Midfall.Compiler.Backend.Poseidon.Key
import Midfall.Compiler.Backend.Poseidon.Group
import Midfall.Compiler.Backend.Poseidon.Field
import Midfall.Compiler.Backend.Poseidon.Data
import Midfall.Compiler.Backend.Poseidon.Basis
import Midfall.Compiler.Backend.Insertion
import Midfall.Compiler.Backend.ExampleSyntax
import Midfall.Compiler.Backend.ExamplePins
import Midfall.Compiler.Backend.ExampleDirectCompiled
import Midfall.Compiler.Backend.ExampleAligned
import Midfall.Compiler.DeciderRequest.Correct
import Midfall.Compiler.Decider.Provenance
import Midfall.Compiler.CarriedExample.Calls
import Midfall.Compiler.DeciderRequest.Compile
import Midfall.Compiler.Decider.Start
import Midfall.Compiler.Decider.Site
import Midfall.Compiler.CarriedExample.Native
import Midfall.Compiler.CarriedExample.Digests
import Midfall.Compiler.CarriedExample.Inner
import Midfall.Compiler.CarriedExample.Input
import Midfall.Compiler.CompactDirect.Certificate
import Midfall.Compiler.DeciderRequest.Profile
import Midfall.Compiler.DeciderRequest.Model
import Midfall.Compiler.DeciderRequest.Format
import Midfall.Compiler.Decider.Wire
import Midfall.Compiler.Decider.Runtime
import Midfall.Compiler.Decider.RoutinesLookup
import Midfall.Compiler.Decider.Routines
import Midfall.Compiler.Decider.Program
import Midfall.Compiler.Decider.Plain
import Midfall.Compiler.Decider.Parsing
import Midfall.Compiler.Decider.PairLegacy
import Midfall.Compiler.Decider.Pair
import Midfall.Compiler.Decider.Method
import Midfall.Compiler.Decider.Key
import Midfall.Compiler.Decider.Inspect
import Midfall.Compiler.Decider.Execution
import Midfall.Compiler.Decider.Dispatch
import Midfall.Compiler.Decider.Detect
import Midfall.Compiler.Decider.Deployment
import Midfall.Compiler.Decider.DeployScanner
import Midfall.Compiler.Decider.DeployRun
import Midfall.Compiler.Decider.DeployPair
import Midfall.Compiler.Decider.DeployEntry
import Midfall.Compiler.Decider.DeployCompatibility
import Midfall.Compiler.Decider.DeployAbi
import Midfall.Compiler.Decider.Deploy
import Midfall.Compiler.Decider.Context
import Midfall.Compiler.Decider.Compile
import Midfall.Compiler.Decider.Carrying
import Midfall.Compiler.Decider.Calls
import Midfall.Compiler.CompactDirect.Lower
import Midfall.Compiler.CompactDirect.Generate
import Midfall.Compiler.CompactDirect.Families
import Midfall.Compiler.Compact.DeciderPublic
import Midfall.Compiler.Compact.Decider
import Midfall.Compiler.Backend.Templates
import Midfall.Compiler.Backend.Smoke
import Midfall.Compiler.Backend.Profile
import Midfall.Compiler.Backend.Patch
import Midfall.Compiler.Backend.Linear
import Midfall.Compiler.Backend.ExampleWeights
import Midfall.Compiler.Backend.ExampleVmTokens
import Midfall.Compiler.Backend.ExampleSource
import Midfall.Compiler.Backend.ExampleSmoke
import Midfall.Compiler.Backend.ExampleShell
import Midfall.Compiler.Backend.ExampleSharedText
import Midfall.Compiler.Backend.ExampleScope
import Midfall.Compiler.Backend.ExampleRead
import Midfall.Compiler.Backend.ExamplePoint
import Midfall.Compiler.Backend.ExamplePcs
import Midfall.Compiler.Backend.ExampleNumerator
import Midfall.Compiler.Backend.ExampleMain
import Midfall.Compiler.Backend.ExampleHelpers
import Midfall.Compiler.Backend.ExampleHeader
import Midfall.Compiler.Backend.ExampleFile
import Midfall.Compiler.Backend.ExampleDirectTokens
import Midfall.Compiler.Backend.ExampleCode
import Midfall.Compiler.Evaluator.Rigid
import Midfall.Compiler.Evaluator.Quotient
import Midfall.Compiler.Evaluator.Public
import Midfall.Compiler.Evaluator.Permissions
import Midfall.Compiler.Evaluator.Open
import Midfall.Compiler.Evaluator.Model
import Midfall.Compiler.Evaluator.Mimic
import Midfall.Compiler.Evaluator.Linearization
import Midfall.Compiler.Evaluator.Execute
import Midfall.Compiler.Evaluator.Dispatch
import Midfall.Compiler.Evaluator.Control
import Midfall.Compiler.Evaluator.Congruence
import Midfall.Compiler.Decider.Variant
import Midfall.Compiler.Decider.Suffix
import Midfall.Compiler.Decider.Stages
import Midfall.Compiler.Decider.Shell
import Midfall.Compiler.Decider.Read
import Midfall.Compiler.Decider.PrefixRun
import Midfall.Compiler.Decider.PrefixPoints
import Midfall.Compiler.Decider.PrefixMemory
import Midfall.Compiler.Decider.Prefix
import Midfall.Compiler.Decider.Outline
import Midfall.Compiler.Decider.Operate
import Midfall.Compiler.Decider.Numerator
import Midfall.Compiler.Decider.Network
import Midfall.Compiler.Decider.Lex
import Midfall.Compiler.Decider.Join
import Midfall.Compiler.Decider.Finish
import Midfall.Compiler.Decider.Engine
import Midfall.Compiler.Decider.Classify
import Midfall.Compiler.Decider.Assemble
import Midfall.Compiler.Decider.Arithmetic
import Midfall.Compiler.CompactDirect.Recognize
import Midfall.Compiler.Compact.Test
import Midfall.Compiler.Compact.Sums
import Midfall.Compiler.Compact.PublicPlan
import Midfall.Compiler.Compact.PublicKey
import Midfall.Compiler.Compact.PublicCheck
import Midfall.Compiler.Compact.Public
import Midfall.Compiler.Compact.Plan
import Midfall.Compiler.Compact.Generate
import Midfall.Compiler.Compact.Coherence
import Midfall.Compiler.Compact.Base
import Midfall.Compiler.Backend.Spine
import Midfall.Compiler.Backend.Simulate
import Midfall.Compiler.Backend.Segments
import Midfall.Compiler.Backend.Roundtrip
import Midfall.Compiler.Backend.Region
import Midfall.Compiler.Backend.Prologue
import Midfall.Compiler.Backend.Outputs
import Midfall.Compiler.Backend.Lossless
import Midfall.Compiler.Backend.KeySections
import Midfall.Compiler.Backend.Header
import Midfall.Compiler.Backend.Glyph
import Midfall.Compiler.Backend.Dual
import Midfall.Compiler.Backend.Cuts
import Midfall.Compiler.Backend.Capture
import Midfall.Compiler.Accumulator.Protect
import Midfall.Compiler.Accumulator.PcsFrame
import Midfall.Compiler.Accumulator.Pcs
import Midfall.Compiler.Accumulator.KeyHeader
import Midfall.Compiler.Accumulator.KeyGuard
import Midfall.Compiler.Accumulator.KeyEnvelope
import Midfall.Compiler.Accumulator.KeyBlock
import Midfall.Compiler.Accumulator.Key
import Midfall.Compiler.Accumulator.Execute
import Midfall.Compiler.Accumulator.Cut
import Midfall.Compiler.Values
import Midfall.Compiler.Evaluator.Unpack
import Midfall.Compiler.Evaluator.Result
import Midfall.Compiler.Evaluator.Invoke
import Midfall.Compiler.Evaluator.Freshness
import Midfall.Compiler.Evaluator.Checks
import Midfall.Compiler.Evaluator.Attempt
import Midfall.Compiler.Decider.Preparation
import Midfall.Compiler.Decider.Balance
import Midfall.Compiler.Backend.ParseShell
import Midfall.Compiler.Backend.ParseBlock
import Midfall.Compiler.Backend.Normal
import Midfall.Compiler.Backend.Exact
import Midfall.Compiler.Backend.Boundary
import Midfall.Compiler.Accumulator.Validation
import Midfall.Compiler.Accumulator.Scratch
import Midfall.Compiler.Accumulator.Right
import Midfall.Compiler.Accumulator.Locals
import Midfall.Compiler.Accumulator.Left
import Midfall.Compiler.Accumulator.Guard
import Midfall.Compiler.Evaluator.Total
import Midfall.Compiler.Evaluator.Responses
import Midfall.Compiler.Evaluator.Inputs
import Midfall.Compiler.Evaluator.Hydrate
import Midfall.Compiler.Evaluator.Guards
import Midfall.Compiler.Evaluator.Generate
import Midfall.Compiler.Evaluator.Failure
import Midfall.Compiler.Evaluator.Entry
import Midfall.Compiler.Evaluator.Certificate
import Midfall.Compiler.Evaluator.Calls
import Midfall.Compiler.Evaluator.Caller
import Midfall.Compiler.Evaluator.Arithmetic
import Midfall.Compiler.Decider.Transport
import Midfall.Compiler.Decider.Profile
import Midfall.Compiler.Decider.Native
import Midfall.Compiler.Batch.Step
import Midfall.Compiler.Batch.Program
import Midfall.Compiler.Batch.Pack
import Midfall.Compiler.Batch.Mix
import Midfall.Compiler.Batch.Layout
import Midfall.Compiler.Batch.Hash
import Midfall.Compiler.Batch.Group
import Midfall.Compiler.Batch.Combination
import Midfall.Compiler.Batch.Certificate
import Midfall.Compiler.Batch.Buffer
import Midfall.Compiler.Backend.Replace
import Midfall.Compiler.Backend.ParseWords
import Midfall.Compiler.Backend.ParseStmt
import Midfall.Compiler.Backend.ParseExpr
import Midfall.Compiler.Backend.ParseCompound
import Midfall.Compiler.Backend.KeyText
import Midfall.Compiler.Backend.ExampleKeySource
import Midfall.Compiler.Accumulator.Store
import Midfall.Compiler.Accumulator.ShiftRun
import Midfall.Compiler.Accumulator.ShiftLoop
import Midfall.Compiler.Accumulator.Shift
import Midfall.Compiler.Accumulator.Raw
import Midfall.Compiler.Accumulator.PointRun
import Midfall.Compiler.Accumulator.Point
import Midfall.Compiler.Accumulator.Packing
import Midfall.Compiler.Accumulator.Operations
import Midfall.Compiler.Accumulator.Native
import Midfall.Compiler.Accumulator.MsmRun
import Midfall.Compiler.Accumulator.Msm
import Midfall.Compiler.Accumulator.Linear
import Midfall.Compiler.Accumulator.CoordinateRun
import Midfall.Compiler.Accumulator.Coordinate
import Midfall.Compiler.Accumulator.Carry
import Midfall.Compiler.Evaluator.Schema
import Midfall.Compiler.Evaluator.Pointers
import Midfall.Compiler.Evaluator.Packing
import Midfall.Compiler.Evaluator.Memory
import Midfall.Compiler.Evaluator.Finish
import Midfall.Compiler.Evaluator.Copy
import Midfall.Compiler.Backend.ExampleHashes
import Midfall.Compiler.Backend.ExampleFront
import Midfall.Compiler.Backend.ExampleConstants
import Midfall.Compiler.Accumulator.Scope
import Midfall.Compiler.Accumulator.Program
import Midfall.Compiler.Evaluator.Window
import Midfall.Compiler.Evaluator.Statements
import Midfall.Compiler.Evaluator.Source
import Midfall.Compiler.Evaluator.Progress
import Midfall.Compiler.Evaluator.Expressions
import Midfall.Compiler.Evaluator.Engine
import Midfall.Compiler.Evaluator.Dialect
import Midfall.Compiler.Evaluator.Abstract
import Midfall.Compiler.Codegen.Receipt
import Midfall.Compiler.Codegen.Manifest
import Midfall.Compiler.Codegen.Layout
import Midfall.Compiler.Codegen.Input
import Midfall.Compiler.Codegen.Execution
import Midfall.Compiler.Codegen.Evidence
import Midfall.Compiler.Codegen.Certificate
import Midfall.Compiler.Ceremony.Validate
import Midfall.Compiler.Ceremony.Release
import Midfall.Compiler.Ceremony.Projection
import Midfall.Compiler.Ceremony.Oracle
import Midfall.Compiler.Ceremony.Optimize
import Midfall.Compiler.Ceremony.Hybrid
import Midfall.Compiler.Ceremony.Complete
import Midfall.Compiler.Ceremony.Compile
import Midfall.Compiler.Ceremony.Build
import Midfall.Compiler.Backend.Split
import Midfall.Compiler.Backend.Rows
import Midfall.Compiler.Backend.Format
import Midfall.Compiler.Backend.Constants
import Midfall.Compiler.Backend.BlockDigest
import Midfall.Compiler.Scope.Source
import Midfall.Compiler.Scope.Installation
import Midfall.Compiler.Scope.Frames
import Midfall.Compiler.Scope.Certificate
import Midfall.Compiler.Scope.Arity
import Midfall.Compiler.Permissions.Spill
import Midfall.Compiler.Permissions.Guards
import Midfall.Compiler.Permissions.Certificate
import Midfall.Compiler.Codegen.Wire
import Midfall.Compiler.Codegen.Build
import Midfall.Compiler.Ceremony.Key
import Midfall.Compiler.Ceremony.Input
import Midfall.Compiler.Ceremony.Generate
import Midfall.Compiler.Ceremony.Format
import Midfall.Compiler.Ceremony.Encoding
import Midfall.Compiler.Ceremony.Attestation
import Midfall.Compiler.Backend.Text
import Midfall.Compiler.Backend.ExampleDirect
import Midfall.Compiler.Backend.DirectEvaluation
import Midfall.Compiler.Scope.Variables
import Midfall.Compiler.Scope.Sites
import Midfall.Compiler.Scope.Simulation
import Midfall.Compiler.Scope.Results
import Midfall.Compiler.Scope.Lookup
import Midfall.Compiler.Scope.Execution
import Midfall.Compiler.Scope.Environment
import Midfall.Compiler.Scope.Derivation
import Midfall.Compiler.Scope.Contexts
import Midfall.Compiler.Scope.Builtin
import Midfall.Compiler.Scope.Bindings
import Midfall.Compiler.Request.System
import Midfall.Compiler.Request.Sequence
import Midfall.Compiler.Request.Scalar
import Midfall.Compiler.Request.Regression
import Midfall.Compiler.Request.Natural
import Midfall.Compiler.Request.Key
import Midfall.Compiler.Request.Hybrid
import Midfall.Compiler.Request.Format
import Midfall.Compiler.Request.Expression
import Midfall.Compiler.Request.Compile
import Midfall.Compiler.Request.Columns
import Midfall.Compiler.Request.Codec
import Midfall.Compiler.Permissions.Transfer
import Midfall.Compiler.Permissions.Statements
import Midfall.Compiler.Permissions.Sound
import Midfall.Compiler.Permissions.Memory
import Midfall.Compiler.Permissions.Loops
import Midfall.Compiler.Permissions.Expressions
import Midfall.Compiler.Permissions.Eval
import Midfall.Compiler.Permissions.Dispatch
import Midfall.Compiler.Permissions.Dialect
import Midfall.Compiler.Permissions.Check
import Midfall.Compiler.Permissions.Calls
import Midfall.Compiler.Permissions.Builtin
import Midfall.Compiler.Permissions.Branches
import Midfall.Compiler.Permissions.Bindings
import Midfall.Compiler.Permissions.Arguments
import Midfall.Compiler.Permissions.Analysis
import Midfall.Compiler.Ceremony.Point
import Midfall.Compiler.Backend.ExamplePayload
import Midfall.Compiler.Backend.ExampleModes
import Midfall.Compiler.Backend.ExampleKey
import Midfall.Compiler.Backend.ExampleCalls
import Midfall.Compiler.Scope.Relation
import Midfall.Compiler.Scope.Lexical
import Midfall.Compiler.Scope.Language
import Midfall.Compiler.Scope.Grammar
import Midfall.Compiler.Scope.Check
import Midfall.Compiler.Permissions.Policy
import Midfall.Compiler.Permissions.Operations
import Midfall.Compiler.Permissions.Heap
import Midfall.Compiler.Permissions.Flow
import Midfall.Compiler.Optimized.Runtime
import Midfall.Compiler.Optimized.Regression
import Midfall.Compiler.Optimized.Public
import Midfall.Compiler.Optimized.Invoke
import Midfall.Compiler.Optimized.Continue
import Midfall.Compiler.Optimized.AfterRows
import Midfall.Compiler.Backend.Vectors
import Midfall.Compiler.Backend.ExampleWire
import Midfall.Compiler.Backend.ExampleNative
import Midfall.Compiler.Backend.Digest
import Midfall.Compiler.Scope.Resolution
import Midfall.Compiler.Scope.Read
import Midfall.Compiler.Scope.Proof
import Midfall.Compiler.Scope.Names
import Midfall.Compiler.Scope.Clean
import Midfall.Compiler.Public.Pinned
import Midfall.Compiler.Public.Derived
import Midfall.Compiler.Public.Both
import Midfall.Compiler.Optimized.Views
import Midfall.Compiler.Optimized.Source
import Midfall.Compiler.Optimized.Recognize
import Midfall.Compiler.Optimized.Numerator
import Midfall.Compiler.Optimized.Helpers
import Midfall.Compiler.Optimized.Generate
import Midfall.Compiler.Optimized.Certificate
import Midfall.Compiler.Public.Setup
import Midfall.Compiler.Public.Semantics
import Midfall.Compiler.Public.Profile
import Midfall.Compiler.Public.Correct
import Midfall.Compiler.Public.Build
import Midfall.Compiler.Optimized.Frame
import Midfall.Compiler.Optimized.Execution
import Midfall.Compiler.Optimized.Deliver
import Midfall.Compiler.Optimized.Check
import Midfall.Compiler.Interface.Selectors
import Midfall.Compiler.Interface.Key
import Midfall.Compiler.Interface.Initialization
import Midfall.Compiler.Interface.Dispatch
import Midfall.Compiler.Interface.Contract
import Midfall.Compiler.Interface.Construction
import Midfall.Compiler.Interface.Certificate
import Midfall.Compiler.Interface.Calls
import Midfall.Compiler.Backend.Release
import Midfall.Compiler.Backend.ExampleProfile
import Midfall.Compiler.Backend.Example
import Midfall.Compiler.Agreement
import Midfall.Compiler.Optimized.Statements
import Midfall.Compiler.Optimized.Scope
import Midfall.Compiler.Optimized.Run
import Midfall.Compiler.Optimized.Expression
import Midfall.Compiler.Optimized.Copy
import Midfall.Compiler.Optimized.Call
import Midfall.Compiler.Canonical
import Midfall.Compiler.Backend.Laws
import Midfall.Compiler.Backend.Codec
import Midfall.Compiler.Backend.Alignment
import Midfall.Compiler.Acceptance
import Midfall.Compiler.Transcript.Spared
import Midfall.Compiler.Transcript.Simulation
import Midfall.Compiler.Transcript.Saved
import Midfall.Compiler.Transcript.Preamble
import Midfall.Compiler.Transcript.Memory
import Midfall.Compiler.Transcript.Buffer
import Midfall.Compiler.Parity.Transfer
import Midfall.Compiler.Parity.Tokens
import Midfall.Compiler.Parity.Syntax
import Midfall.Compiler.Parity.Lexer
import Midfall.Compiler.Parity.Check
import Midfall.Compiler.Opening.Restore
import Midfall.Compiler.Opening.Replay
import Midfall.Compiler.Opening.Native
import Midfall.Compiler.Opening.Linear
import Midfall.Compiler.Opening.Initialize
import Midfall.Compiler.Opening.GroupPhase
import Midfall.Compiler.Opening.Execute
import Midfall.Compiler.Middle.Stored
import Midfall.Compiler.Middle.Saved
import Midfall.Compiler.Middle.Rows
import Midfall.Compiler.Middle.Projections
import Midfall.Compiler.Continue
import Midfall.Compiler.Compare.Inverse
import Midfall.Compiler.Compare.Execution
import Midfall.Compiler.Compare.AfterRows
import Midfall.Compiler.Weights.Execution
import Midfall.Compiler.Transcript.Store
import Midfall.Compiler.Transcript.Squeeze
import Midfall.Compiler.Transcript.Script
import Midfall.Compiler.Transcript.Scope
import Midfall.Compiler.Transcript.Safety
import Midfall.Compiler.Transcript.Run
import Midfall.Compiler.Transcript.Row
import Midfall.Compiler.Transcript.Point
import Midfall.Compiler.Transcript.Operations
import Midfall.Compiler.Transcript.Invoke
import Midfall.Compiler.Transcript.Guard
import Midfall.Compiler.Transcript.Expression
import Midfall.Compiler.Transcript.Engine
import Midfall.Compiler.Transcript.Effects
import Midfall.Compiler.Transcript.Coordinate
import Midfall.Compiler.Transcript.Control
import Midfall.Compiler.Transcript.Bindings
import Midfall.Compiler.Transcript.Atomic
import Midfall.Compiler.Release
import Midfall.Compiler.Opening.Tokens
import Midfall.Compiler.Opening.Rotation
import Midfall.Compiler.Opening.Rebuild
import Midfall.Compiler.Opening.Program
import Midfall.Compiler.Opening.Points
import Midfall.Compiler.Opening.PointFacts
import Midfall.Compiler.Opening.Meaning
import Midfall.Compiler.Opening.MapQueries
import Midfall.Compiler.Opening.Layout
import Midfall.Compiler.Opening.Interface
import Midfall.Compiler.Opening.Final
import Midfall.Compiler.Opening.Counts
import Midfall.Compiler.Opening.Columns
import Midfall.Compiler.Opening.Collector
import Midfall.Compiler.Opening.Certificate
import Midfall.Compiler.Opening.Arguments
import Midfall.Compiler.Middle.Transfer
import Midfall.Compiler.Middle.Ready
import Midfall.Compiler.Middle.Packed
import Midfall.Compiler.Middle.Native
import Midfall.Compiler.Middle.Layout
import Midfall.Compiler.Middle.Key
import Midfall.Compiler.Middle.Interface
import Midfall.Compiler.Middle.Helper
import Midfall.Compiler.Middle.Frame
import Midfall.Compiler.Middle.Execution
import Midfall.Compiler.Middle.Delivered
import Midfall.Compiler.Middle.Cut
import Midfall.Compiler.Constructor.Wide
import Midfall.Compiler.Constructor.Vectors
import Midfall.Compiler.Constructor.Validate
import Midfall.Compiler.Constructor.Smoke
import Midfall.Compiler.Constructor.Reuse
import Midfall.Compiler.Constructor.Results
import Midfall.Compiler.Constructor.Relations
import Midfall.Compiler.Constructor.Pairing
import Midfall.Compiler.Constructor.Pair
import Midfall.Compiler.Constructor.Key
import Midfall.Compiler.Constructor.Guards
import Midfall.Compiler.Constructor.Groups
import Midfall.Compiler.Constructor.Effects
import Midfall.Compiler.Constructor.Deploy
import Midfall.Compiler.Constructor.Classification
import Midfall.Compiler.Constructor.Checks
import Midfall.Compiler.Constructor.Certificate
import Midfall.Compiler.Constructor.Arithmetic
import Midfall.Compiler.Constructor.Abi
import Midfall.Compiler.Compare.Wire
import Midfall.Compiler.Compare.Suffix
import Midfall.Compiler.Compare.Run
import Midfall.Compiler.Compare.Combine
import Midfall.Compiler.Compare.Classification
import Midfall.Compiler.Weights.Triple
import Midfall.Compiler.Weights.Sweeps
import Midfall.Compiler.Weights.Sweep
import Midfall.Compiler.Weights.Square
import Midfall.Compiler.Weights.Save
import Midfall.Compiler.Weights.Pass
import Midfall.Compiler.Weights.Layout
import Midfall.Compiler.Weights.Instance
import Midfall.Compiler.Weights.Frame
import Midfall.Compiler.Weights.Domain
import Midfall.Compiler.Weights.Conditional
import Midfall.Compiler.Weights.Code
import Midfall.Compiler.Weights.Body
import Midfall.Compiler.Weights.Blind
import Midfall.Compiler.Weights.BatchInverse
import Midfall.Compiler.Weights.BatchForward
import Midfall.Compiler.Weights.BatchBackward
import Midfall.Compiler.Weights.Batch
import Midfall.Compiler.Transcript.Wire
import Midfall.Compiler.Transcript.Schedule
import Midfall.Compiler.Transcript.Recover
import Midfall.Compiler.Transcript.Pass
import Midfall.Compiler.Transcript.Inputs
import Midfall.Compiler.Transcript.Groups
import Midfall.Compiler.Transcript.Flow
import Midfall.Compiler.Transcript.Fields
import Midfall.Compiler.Transcript.Events
import Midfall.Compiler.Transcript.Dimensions
import Midfall.Compiler.Transcript.Boot
import Midfall.Compiler.Transcript.Advice
import Midfall.Compiler.Opening.Third
import Midfall.Compiler.Opening.Simulate
import Midfall.Compiler.Opening.Rows
import Midfall.Compiler.Opening.Residual
import Midfall.Compiler.Opening.Powers
import Midfall.Compiler.Opening.Peers
import Midfall.Compiler.Opening.Msm
import Midfall.Compiler.Opening.Interpolation
import Midfall.Compiler.Opening.Horner
import Midfall.Compiler.Opening.Factors
import Midfall.Compiler.Opening.EvalSets
import Midfall.Compiler.Opening.Build
import Midfall.Compiler.Opening.Buckets
import Midfall.Compiler.Opening.Batch
import Midfall.Compiler.Opening.Basis
import Midfall.Compiler.Opening.Barycentric
import Midfall.Compiler.Final.Return
import Midfall.Compiler.Final.Program
import Midfall.Compiler.Final.Moves
import Midfall.Compiler.Final.Memory
import Midfall.Compiler.Final.Helper
import Midfall.Compiler.Final.Exact
import Midfall.Compiler.Final.Certificate
import Midfall.Compiler.Final.Answer
import Midfall.Compiler.Constructor.Test
import Midfall.Compiler.Constructor.Subgroup
import Midfall.Compiler.Constructor.Span
import Midfall.Compiler.Constructor.Program
import Midfall.Compiler.Constructor.Profile
import Midfall.Compiler.Constructor.Probe
import Midfall.Compiler.Constructor.Memory
import Midfall.Compiler.Constructor.First
import Midfall.Compiler.Constructor.Clear
import Midfall.Compiler.Weights.Records
import Midfall.Compiler.Weights.Reader
import Midfall.Compiler.Weights.Ops
import Midfall.Compiler.Weights.Link
import Midfall.Compiler.Weights.Interval
import Midfall.Compiler.Weights.Correspondence
import Midfall.Compiler.Weights.BatchFront
import Midfall.Compiler.Weights.BatchCode
import Midfall.Compiler.Stamp
import Midfall.Compiler.SplitLoop
import Midfall.Compiler.Quotient
import Midfall.Compiler.PointCheck.Memory
import Midfall.Compiler.PointCheck.Loop
import Midfall.Compiler.PointCheck.Load
import Midfall.Compiler.PointCheck.Frame
import Midfall.Compiler.PointCheck.External
import Midfall.Compiler.PointCheck.Execution
import Midfall.Compiler.PointCheck.Certificate
import Midfall.Compiler.Opening.Run
import Midfall.Compiler.Opening.Rename
import Midfall.Compiler.Opening.Projection
import Midfall.Compiler.Opening.Live
import Midfall.Compiler.Opening.First
import Midfall.Compiler.Opening.Engine
import Midfall.Compiler.Opening.Control
import Midfall.Compiler.Observation
import Midfall.Compiler.NativeSchedule.Shadow
import Midfall.Compiler.NativeSchedule.Openings
import Midfall.Compiler.NativeSchedule.Collection
import Midfall.Compiler.NativeSchedule.Arguments
import Midfall.Compiler.Final.Profile
import Midfall.Compiler.Final.Input
import Midfall.Compiler.Admission
import Midfall.Compiler.Opening.Expressions
import Midfall.Compiler.Opening.ScalarFrame
import Midfall.Compiler.Opening.Memory
import Midfall.Compiler.Opening.Curve
import Midfall.Compiler.Opening.Inverse
import Midfall.Compiler.Opening.Records
import Midfall.Compiler.Opening.Calls
import Midfall.Compiler.Opening.GroupExec
import Midfall.Compiler.Opening.External
import Midfall.Compiler.Opening.ScalarExec
import Midfall.Compiler.Opening.Atomic
import Midfall.Compiler.PointCheck.Program
import Midfall.Compiler.PointCheck.Layout
import Midfall.Compiler.Weights.Image
import Midfall.Compiler.Weights.Memory
import Midfall.Compiler.Weights.Order
import Midfall.Compiler.Weights.Public
import Midfall.Compiler.Weights.Fixed
import Midfall.Compiler.Commitment
import Midfall.Compiler.Labels
import Midfall.Compiler.Numerator
import Midfall.Compiler.VmExecution.Guarded
import Midfall.Compiler.DirectLive
import Midfall.Compiler.VmExecution.Certificate
import Midfall.Compiler.VmExecution.Scope
import Midfall.Compiler.VmExecution.Program
import Midfall.Compiler.VmExecution.Segments
import Midfall.Compiler.VmExecution.Deliver
import Midfall.Compiler.VmExecution.Native
import Midfall.Compiler.VmExecution.Windows
import Midfall.Compiler.DirectFamilies.Execution
import Midfall.Compiler.DirectFamilies.Middle
import Midfall.Compiler.DirectFamilies.Prefix
import Midfall.Compiler.DirectFamilies.Weight
import Midfall.Compiler.DirectFamilies.Check
import Midfall.Compiler.DirectFamilies.Compare
import Midfall.Compiler.DirectFamilies.Frame
import Midfall.Compiler.Invoke
import Midfall.Compiler.Assembly
import Midfall.Compiler.Dispatch
import Midfall.Compiler.Weights.Source
import Midfall.Compiler.GuardedSource
import Midfall.Compiler.Bundle
import Midfall.Compiler.VmExecution.Run
import Midfall.Compiler.VmExecution.Control
import Midfall.Compiler.VmExecution.Atomic
import Midfall.Compiler.VmExecution.Expressions
import Midfall.Compiler.VmExecution.Pow
import Midfall.Compiler.VmExecution.Bindings
import Midfall.Compiler.VmExecution.Builtins
import Midfall.Compiler.VmExecution.Memory
import Midfall.Compiler.VmExecution.Data
import Midfall.Compiler.DirectFamilies.Closed
import Midfall.Compiler.DirectFamilies.Guard
import Midfall.Compiler.DirectFamilies.Bindings
import Midfall.Compiler.DirectFamilies.Compile
import Midfall.Compiler.DirectFamilies.Lookup
import Midfall.Compiler.DirectFamilies.Expression
import Midfall.Compiler.DirectFamilies.Permutation
import Midfall.Compiler.DirectFamilies.Simulation
import Midfall.Compiler.DirectFamilies.Inverse
import Midfall.Compiler.DirectFamilies.Guarded
import Midfall.Compiler.DirectFamilies.Terms
import Midfall.Compiler.Wire
import Midfall.Compiler.NativeSchedule.Bridge
import Midfall.Compiler.NativeSchedule.Run
import Midfall.Compiler.NativeSchedule.ReadRows
import Midfall.Compiler.NativeSchedule.Advice
import Midfall.Compiler.At
import Midfall.Compiler.Shape
import Midfall.Compiler.Envelope
import Midfall.Compiler.Fail
import Midfall.Compiler.NativeSchedule.Check
import Midfall.Compiler.KeyHeader
import Midfall.Compiler.KeyLoad
import Midfall.Compiler.Execution
import Midfall.Compiler.Entry
import Midfall.Compiler.SharedSlices
import Midfall.Compiler.Parameters
import Midfall.Compiler.LinearNative
import Midfall.Compiler.Slices
import Midfall.Compiler.Linear
import Midfall.Compiler.Sequences
import Midfall.Compiler.SplitProgress
import Midfall.LoweringV3.QuotientRows
import Midfall.Compiler.Solidity
import Midfall.Compiler.SourceLink
import Midfall.Compiler.DirectSyntax
import Midfall.Compiler.KeyConstructor
import Midfall.Compiler.KeyImage
import Midfall.Compiler.Shell
import Midfall.Compiler.Source
import Midfall.Compiler.DirectText
import Midfall.Compiler.DirectCompile
import Midfall.Compiler.DirectGenerated
import Midfall.Compiler.Shared
import Midfall.Compiler.DirectPlan
import Midfall.Compiler.DirectRender
import Midfall.Compiler.DirectPrefix
import Midfall.Compiler.Initialize
import Midfall.Compiler.Accumulate
import Midfall.Compiler.Regions
import Midfall.Compiler.Writes
import Midfall.Compiler.DirectYul
import Midfall.Compiler.DirectTree
import Midfall.Compiler.DirectLayout
import Midfall.Compiler.Pool
import Midfall.Compiler.VmCompile
import Midfall.Compiler.FamilyShape
import Midfall.Compiler.Schedule
import Midfall.Compiler.Gap
import Midfall.Compiler.NativeShape
import Midfall.Compiler.Counts
import Midfall.Compiler.Runs
import Midfall.Compiler.VmGates
import Midfall.Compiler.Image
import Midfall.Compiler.Packets
import Midfall.Compiler.Payload
import Midfall.Compiler.Frame
import Midfall.Compiler.SegmentExamples
import Midfall.Compiler.Segment
import Midfall.Compiler.Polynomial
import Midfall.Compiler.Decode
import Midfall.Compiler.Trace
import Midfall.Compiler.Step
import Midfall.Compiler.Instruction
import Midfall.Compiler.Symbol
import Midfall.Compiler.VmExpr
import Midfall.Compiler.NativeGates
import Midfall.Compiler.Gates
import Midfall.Compiler.Direct
import Midfall.Compiler.Compile
import Midfall.Compiler.Validation
import Midfall.Compiler.Input
import Midfall.Compiler.CheckedGenerator
import Midfall.Compiler.Transport
import Midfall.Compiler.QuotientFold
import Midfall.Compiler.RuntimeGoal

import Midfall.Compiler.Coverage.Seeded.Fourier
import Midfall.Compiler.Coverage.Seeded.Basis
import Midfall.Compiler.Coverage.Seeded.Commit
import Midfall.Compiler.Coverage.Seeded.Setup
/- Independent audit of the public compiler lemmas. Every release gate also
   needs its own application to a concrete implementation. A proof conditional
   on an open premise only establishes an intermediate result. -/
#assert_axioms Midfall.Lowering.feToU256_frToRepr [propext, Quot.sound] native []

#assert_axioms Midfall.CheckedGenerator.v3_excludes_direct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.generateChecked_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.emitChecked_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.honest_observations [propext, Classical.choice, Quot.sound] native []

#assert_axioms Midfall.CheckedGenerator.raw_iff_exists_native [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.wireFacts_of_validV3 [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.same_calls [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.encoded_iff_wire [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.native_iff_leanAccepts_of_encoded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.transport_iff_acceptedWire [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.acceptedWire_of_schedule [propext, Classical.choice, Quot.sound] native []

#assert_axioms Midfall.CheckedGenerator.Fold.reference [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Fold.direct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Fold.vm_main [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Fold.vm_selector [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Fold.same_bucket [propext, Classical.choice, Quot.sound] native []

#assert_axioms Midfall.CheckedGenerator.Runtime.success_implies_acceptance [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Runtime.success_has_native_preimage [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Runtime.raw_funded_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Runtime.native_funded_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Runtime.two_modes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.rootCheck_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.pointCheck_iff [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.keyCheck_iff [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.profileCheck_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.payloadCheck_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.environmentCheck_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.supported_of_checks [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.valid_of_checks [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.compileVm_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.compileVm_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.checkVmFiles_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.reject_other_files [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.lower_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.compilePolys_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.compileGates_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.gate_count [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.native_split [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.native_gates_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.toExpr_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.reference_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.three_way [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.symbolic_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.run_step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.walk_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.result_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.execute_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.equivalent_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.check_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.segment_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Examples.checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Examples.refused [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.resolved_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.row_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.pinned_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.PayloadAt.segment [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.packets_items [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.checked_packet [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.body_in_image [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.interpreted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.validateGates_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.GateCertificate.correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.compileGatesVm_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Runs.bind [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Runs.fail [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Runs.forIn_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Runs.fold_projection [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.perm_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.lookup_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.trash_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.finish_shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.native_shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Fold.selector_from [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Fold.selector_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.all_sites [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.all_columns [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.fold_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.arities_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.native_order [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.native_fold [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.validate_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.compile_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.compile_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.constant_slot [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.small_constant [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.slot_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.pool_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.rotated_uncommitted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.neg_word [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.gate_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Tree.run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.gate_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.gate_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Write.stored [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.run_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.run_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.run_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Layout.Valid.distinct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Ready.write [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.StateOK.add [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.StateOK.gates [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.initialized [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.prefix_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.finish_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.vm_shared [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.wireCheck_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.common_interface [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.checkShared_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.plan_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.generated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.compile_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.files_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Certificate.word [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Write.printed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Certificate.source [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Source.numeral_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Source.lex_utf8 [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Source.eat_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Source.Key.image [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Source.Key.word_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Source.Key.returned [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Source.Key.runs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Source.Key.runs_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Source.Key.deposited [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Source.Key.exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.parse_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.parsed_parts [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Source.checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Source.Linked.body [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Source.Linked.vm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Source.Linked.key_runs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.pair_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.compile_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.checkFiles_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.key_execution [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.qvm_source [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.direct_source [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.LoweringV3.QuotientRows.qlin_split_loop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Splitting.start [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Splitting.powers [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Splitting.segment_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Sequence.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Sequence.stop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Sequence.singleton [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Sequence.scope [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Linear.shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Linear.emitted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Linear.emitted_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.target_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.slices [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.native_scalars [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.linear_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Parameters.lookup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Parameters.entry [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Certified.entry [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.pre_parts [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.body_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.post_parts [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.entered [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.rejectABI [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.rejectMemory [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.run_tail [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.fail_head [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.rollback [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.copied_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.copied_word [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.copied_constant [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.copied_touch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.guard_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.copy_step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.LoadFacts.slice [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.header_word [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.header_exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.NativeSchedule.check_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.NativeSchedule.point_sets_width [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.fail_code [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.fail_call [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.fail_if [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.has_fail [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.flag_step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.sizes_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.checks_open [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.checks_revert [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.head_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.shape_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.load_open [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.load_revert [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.At.step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.At.done [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.commit_reject [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.key_cut [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.NativeSchedule.parseTrace_advice_single [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.NativeSchedule.rows_of_parse_read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.NativeSchedule.algebra_parts [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.NativeSchedule.reachable_point_sets [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.NativeSchedule.prepare_log_slots [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.NativeSchedule.accepted_wire [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.NativeSchedule.transport [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Certified.accepted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Certified.transport [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Certified.preimage [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.pair_wire [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.queries_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.minus_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.Checks.chain [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.partials_bind [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.derivative_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.partials_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.column_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.permutation_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.expression_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.trash_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.compress_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.denominators_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.helper_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.helpers_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.lookup_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.lookupList_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.trashList_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.compile_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.native_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.bindings_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.bindings_read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.bindings_widths [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.tree_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.guard_pass [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.guard_fail [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.guard_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.terms_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.Value.reduce_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.Value.canonical_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.plus_word [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.times_word [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.Effects.written [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.Effects.frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.Effects.frameByte [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.read_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.builtin_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.get_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.update_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.restore_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.Pow.call [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.Pow.value_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.Pow.available_of_present [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.evaluate_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.testWord_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.bindVar_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.assignVar_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.discard_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.start_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.dispatch_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.iteration_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.execute_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.run_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.run_plain [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.run_all [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.entry_cut [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.protect_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.guarded_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.guardedPair_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.checkGuarded_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Protected.program [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Bundle.scope_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.guarded_key_cut [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Protected.key [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.binders [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.hoist_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.pre_safe [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.pre_parts [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.dispatch_method [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.dispatch_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.bounds_of_envelope [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.call_of_context [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.fresh_clear [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.no_not_yes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Starts.fuse [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.fused [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.front_guard [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.getters [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.nonpayable [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.guarded_invoke [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.through_key [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.invalid_shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.one_change [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.many_changes [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.family_changes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.Supported.preserve_inputs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.Sparse.value_collect [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.equivalent_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.verify_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.sumTerms_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.totals_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.expected_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.selector_total [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.Setup.preserved [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.prefix_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.final_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.fields_ready [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.current_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.family_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.verify_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.verify_native [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.guarded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Direct.Structured.guarded_all [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.window_runtime [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.window_loaded [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.Live.ready [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.gate_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.native_result [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.horner_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.missing_bucket [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.Safe.live [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.matchesAt_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.deliver [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.Addressed.loaded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.segment [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.check_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.Verified.exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.Verified.all [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.no_shadow [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.scope_available [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.validated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.Verified.native [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.Verified.agreement [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.connected [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.slice_read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.direct_constants [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.direct_setup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.Behavior.normal_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.Behavior.unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Vm.Execution.guarded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.vm_result [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.direct_result [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.numerator_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Fold.keys_linear [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Fold.bucket_of_mem [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Fold.column_mem [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Fold.emit_selectors [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Fold.limb_walk [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Fold.query_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.fixed_rows [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.public_rows [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.native_window [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.stream_inj [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.memory_read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.stream_evaluate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.check_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.block_read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.PointCheck.offsets_eq [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.PointCheck.Good.decode [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.PointCheck.decoded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.PointCheck.closed [propext] native []
#assert_axioms Midfall.CheckedGenerator.PointCheck.hoist [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.action_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.assign_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.bindLet_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.inverse_call [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.inverse_call_zero [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.staticcall [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.returned_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.call_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.readCall_sound [propext] native []
#assert_axioms Midfall.CheckedGenerator.Opening.msm_records_full [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.add_record [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.inverse_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.Curve.of_holds [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.Curve.msm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.Ready.store [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.Ready.copy [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.frame_stores [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.inverse_staticcall [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.expression_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.test_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Exact.step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Stamped.enter [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Stamped.reject [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Stamped.reduce [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Final.key_window [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Final.input_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Final.check_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Final.gas_exact [] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Exact.finish [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Exact.iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.At.reject [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.accepted_eligible [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.retained [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.execute_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.run_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.PointCheck.run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.PointCheck.pass [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.PointCheck.fail [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.PointCheck.normal_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.PointCheck.unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.PointCheck.canonical [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.PointCheck.bad_decode [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.PointCheck.run_point [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.PointCheck.Checks.append [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.PointCheck.Checks.scope [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.PointCheck.calls_functional [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.PointCheck.failure_staticcall [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.PointCheck.test_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.PointCheck.singleton_pairs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.PointCheck.singleton_valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.PointCheck.valid_output [propext] native []
#assert_axioms Midfall.CheckedGenerator.PointCheck.valid_iff_decode [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.PointCheck.Frame.copied [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.PointCheck.Frame.deployed [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.PointCheck.Frame.free [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.PointCheck.run_post [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.PointCheck.run_loop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.PointCheck.Frame.erased [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.PointCheck.prepared_frame [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.PointCheck.static_frame [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.PointCheck.prepared_valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Protected.query [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.revert_no [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.quotient_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.quotient_cut [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.LoweringV3.QuotientRows.Split.all [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.stamp_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.stamp_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.stampPair_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Bundle.stamped_scope [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Stamped.invoke [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.Batch.emitted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.Batch.hasBatch_of_generated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.Batch.front [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.Batch.bridge [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.Batch.push [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.evaluations_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.AlgebraMemory.openings [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.AlgebraMemory.reads [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.AlgebraMemory.scalar_agreement [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.Writes.preserve [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.stored_cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.stored_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.Instances.cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.native_image [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.AlgebraMemory.link [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.deref [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.plus [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.times [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.minus [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.iter [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.read_rows_of_trace [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.trace_shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.permutation_widths [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.no_challenges [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.run_clear [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.run_first [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.reject_first [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.run_write [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.run_copy [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.Probe.eval_call [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.Probe.eval_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.words_append [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.Span.split [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.Span.read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.badPoint_decodes [propext] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.badPoint_on_curve [propext] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.badPoint_invalid [propext] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.Test.run [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.if_fail [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Final.helper_split [] native []
#assert_axioms Midfall.CheckedGenerator.Final.run_static [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Final.run_tail [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Final.run_slices [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Final.run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Final.at_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Final.classify [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Final.exact [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Final.remainder_exact [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Final.run_helper [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Final.run_pairing [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Final.prepared_input [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Final.answered_word [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Final.result_world [propext] native []
#assert_axioms Midfall.CheckedGenerator.Final.honest [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Final.flag_fail [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Final.run_init [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Final.run_moves [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Final.helper_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Final.routines [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Final.pairing_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Final.finish_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Final.run_finish [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Final.terminal_ret [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Final.terminal_world [propext] native []
#assert_axioms Midfall.CheckedGenerator.Final.observations [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Final.run_terminal [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.Row.value_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.Basis.materialize [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.batch_value [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.Basis.populate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.Basis.build [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.Basis.all_evals [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.Row.guard_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.Row.collapsed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.eval_polynomial [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.term_value [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.interpolate_value [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.inner_msm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.basis_ne [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.basis_right [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.truncate_word [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.PowerTable.weights [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.nativeStep_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.Shape.fEval [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.Shape.collapsed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.simulate_rows [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.Rename.construct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.phase_reads [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.scatter_advice [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.boot_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.Reads.dimensions [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.Dimensions.helpers [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.tail_events [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.good_word [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.decoded_checks [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.fields_decode [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.trace_flow [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.Reads.flow [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.products_pass [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.trash_pass [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.multiplicities_pass [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.lookup_pass [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.fields_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.inst_read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.Witness.laid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.Pass.many [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.Pass.mapM [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.Pass.foldEmpty [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.Pass.absorbed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.squeeze_facts [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.Dimensions.full_tags [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.recover [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.counts [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.total [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.parts [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.cursor_start [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.Flow.wire_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.Batch.execute [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.Batch.call [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.Batch.backward_exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.Batch.forward_exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.Batch.bridge_inverse [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.Batch.pop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.Batch.finish_exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.blind_exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.sweep_sequence [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.finish_sequence [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.body_exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.Config.hoist_empty [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.conditional [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.invert_exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.combine [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.domain_zero [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.RowsRead.power [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.nonzero_denoms [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.native_weights [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.nodes_split [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.negative_nodes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.Changed.word [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.Changed.bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.Changed.transcript [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.Written.algebra [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.instance_exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.stageCheck_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.Fits.bounds [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.evaluations_pass [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.restore_final [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.save_exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.square_loop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.start_exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.Sweep.loop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.sweep_exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.first_exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.second_exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.native_split [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compare.native_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compare.native_linear_error [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compare.native_pcs_error [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compare.native_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compare.linear_error [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compare.pcs_error [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compare.accepts_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compare.instance_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compare.exact_of_pcs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compare.run_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compare.suffix_exact [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compare.messages_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compare.decoded_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compare.verify_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.decode_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.address_load [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.entry_ready [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.run_inverse [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.run_addition [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.run_scalar [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.raw [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.exact [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.deploy [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.Checks.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.run_probe [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.run_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.install_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.key_mismatch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.failed_probe [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.Run.unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.nonpayable [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.malformed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.after_pass [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.after_abort [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.responds [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.Probe.effects [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.Probe.addZero_answered [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.Probe.addGen_answered [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.Probe.scaleGen_answered [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.Probe.pass [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.Probe.fail [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.Probe.positive_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.runtime_guard [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.attached_wf [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.pair_run_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.paired_raw [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.paired_suffix [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.paired_canonical [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.Probe.cancel_answered [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.Probe.twice_answered [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.Probe.identity_answered [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.Probe.inverse_answered [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.Probe.wide_answered [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.Probe.subgroup_answered [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.Probe.expected_passes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.run_pairing [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.run_large [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.smoke [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.abort_probe [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.abort_first [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.Smoke.unique [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.validated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.validate_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.invTwo_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.Probe.expected_span [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Constructor.wide_msm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.rest_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.program_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.cut [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.deliver [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.next_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.execute [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.byte_of_word [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.preserves [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.Preserves.bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.Preserves.points [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.Preserves.evals [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.batch_lookup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.has_batch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.key_cell [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.weight_header [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.key_data [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.Layout.atRegion [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.Layout.keySize [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.check_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.linearize_error [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.linearize_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.wordsAt.split [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.wordsAt.point [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.wordsAt.nth [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.wordsAt.points [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.key_points [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.prepare [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.ParserLive.transfer [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.kept_evals [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.Rename.proof [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.samePoint_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.Rename.advice [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.Rename.sigma [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.Certificate.counts [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.vCalc [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.Relates.finalCom [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.correct_point [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.Rename.queries [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.basis_inputs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.ScalarMemory.word [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.point_facts [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.Counts.lengths [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.packed_slots [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.lookup_rebuild [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.trash_rebuild [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.Domain.rotation [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.tokens [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.scalar_stored [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.release_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.release_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.releasePair_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Released.constructor_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.declare_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.assign_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.action_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.perform_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.bindings_initial [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.get_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.put_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.pop_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.sequence_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.iteration_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.one_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.execute_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.coordinate_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.coordinate_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.shift_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.mask_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.valid_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.clean_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.apply_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.Same.trans [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.followed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.block_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.start_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.args_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.eval_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.test_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.true_branch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.guard_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.invoke_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.plain_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.rhs_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.scalar_flag [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.combine [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.pair_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.operation_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.cd_next [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.copy_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.point_body [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.point_call [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.saved_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.saved_cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.translated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.complete.valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.complete.clean [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.safe_cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.check_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.Routines.extend [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.routines [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.squeeze_body [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.squeeze_call [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.init_call [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.store_call [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.rotated_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.execute [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.execute_all [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compare.after_rows [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compare.complete [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compare.emitted [propext] native []
#assert_axioms Midfall.CheckedGenerator.Compare.sites [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compare.declaration_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compare.inverse_lookup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compare.has_inverse [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.after_parser [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Released.continuation [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Released.runtime [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.rows_slots [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.rows_events [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.saved [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.saved_points [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.saved_scalars [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.saved_qevals [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.saved_advice [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.saved_groups [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.execute_pcs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.Interprets.at_zero [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.Interprets.nonzero [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.Interprets.fEval [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.prepared_context [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.ready [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.interprets [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.linear_query [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.Interprets.native [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.first_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.second_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.third_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.collector_success [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parity.check_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parity.SameTokens.original [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parity.SameFiles.trans [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parity.lex_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parity.Scanned.utf8 [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parity.body_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parity.verifier_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parity.numeric_distinct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parity.line_annotation [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parity.SameFiles.bindings [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parity.SameFiles.key_runs_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parity.SameFiles.pairs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parity.SameFiles.constructors [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parity.SameFiles.calls [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parity.SameFiles.validate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.fr_input [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.Buffer.point [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.Buffer.scalar [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.Buffer.squeeze [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.Buffer.cut [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.append_word [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.append_copy [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.digest_word [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.roll_buffer [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.start_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.public_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.preamble_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.Witness.boot [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.Witness.saved [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.Checked.key [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.Checked.saved [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.advance [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.simulation [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.Spared.byte [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.Spared.bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.Spared.load [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.Row.retain [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Exact.unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Exact.classify [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Exact.no_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Certified.method [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Released.raw [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Released.preimage [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Released.native [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.points [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.aligned [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.x_zero_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.codec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.functional [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.available [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.holds [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.laws [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.model [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.vm_raw [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.direct_plan_raw [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.direct_raw [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Certified.layout [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Certified.interface [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.invoke_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.byte_at [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.copy_succ [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.copyWords_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.evaluate_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.testWord_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.run_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.find_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.localValue_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.initial_bindings [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.outputs_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.bindOne_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.assignOne_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.copy_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.discard_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.arity [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Certified.encoding_error [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Released.encoded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Released.agreement [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Released.same_result [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.admissible [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.installed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.empty_rejected [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.generated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.coherent [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.profile [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.witness [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.certify [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.single [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.pair [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.both [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.paid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.unknown [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.short [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.malformed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.getters [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.build [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.authorized [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.verify [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.dispatch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.calls [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.total [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.terminates [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.runtimeAfter [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.gettersAfter [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.callsAfter [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.anyValue [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.execute [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Released.publicAPI [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Released.externalAPI [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Interface.guard_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Interface.accepts_exact [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Interface.installed_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.constructorResult [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.constructorTotal [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.constructorPaid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.constructorOverflow [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.constructorMalformed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.constructorOverlap [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.constructorMismatch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.install [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.transfer [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Interface.short_unknown [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Interface.unknown [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Interface.malformed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Interface.other_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Interface.CallResult.terminal [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Interface.Terminal.unique [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Interface.Terminal.effects [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Interface.Initialized.transfer [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Interface.Deployment.transfer [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.pairedRaw [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.pairedPaid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.pairedTotal [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.pairedArgs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.initialized [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.deployArgs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.deploy [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.deploySuffix [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Interface.key_world [propext] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Interface.key_output [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Interface.key_transfer [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.keyInit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.keyState [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.keyPaid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.keyRun [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.keyBytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Interface.build_selector [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Interface.authorized_selector [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Interface.verify_selector [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Interface.layout_selector [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Interface.key_selector [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Interface.panic_selector [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Interface.distinct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Interface.build_suffix [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Interface.authorized_suffix [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Interface.verify_suffix [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.verify_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.horner_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.delivered [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.verify_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.guarded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.guarded_all [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.same_as_literal [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.initialized [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.writes_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.simulate_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.compile_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.compilePair_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.identity [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.exact_files [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.tamper [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.released [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.layout [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.common_layout [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.source [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.compile_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.checkFiles_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.SourceCorrect.initialized [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.SourceCorrect.deploy [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.checked_execution [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.certified_compiler [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.input [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.in_vm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.in_direct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.provenance [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.same_fingerprint [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.linked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.equivalent [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.Equivalent.complete [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.wrong_arity [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.base_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.Base.same_fingerprint [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.lagrange_base [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.tau_check [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.Base.coherent [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.coherent [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.source_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.compile_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.base [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.checkFiles_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.Verified.setup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.Verified.numerator [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.independent [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.Agreement.same [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.Agreement.verdict [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.initialized [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.both [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.checkPair [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.of_publicAPI [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.equivalent_of_api [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.replacement [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.replacement_after [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.replacement_both [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.Pinned.delta_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.Pinned.field_valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.Pinned.laws [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.Pinned.correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.Pinned.accepted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.Pinned.after [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.Pinned.pair [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.no_builtin [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.builtin_parse [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.builtin_call [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.distinct_builtin [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.literal_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.line_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.spine_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.region_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.checkRegion_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.clean_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.main_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.read_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Read.arity [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Read.effect [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Digest.hash_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.evaluation [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.classify [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.verdict [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.accepted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.changed_opening [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.layouts [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.packet_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.wire_transport [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.raw_witness [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Digest.frozen_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.Verified.after_rows [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.Verified.continuation [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.Verified.scope_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.Verified.invoke [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.certified_compiler [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.publicAPI [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.equivalent [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.deployed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.deploy [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.checked_execution [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.agreement [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.Verified.entry [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.Verified.runtime [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.Valid.meet_left [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.Valid.meet_right [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.Valid.load [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.Valid.forget [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.Valid.store [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.Valid.copyKey [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.Range.weaken [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.Range.outside [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.Load.weaken [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.writes_protected [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.check_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Checked.valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Checked.bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.same_check [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Checked.transfer [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.ordinary [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.constant_read [propext] native []
#assert_axioms Midfall.CheckedGenerator.Scope.literal_read [propext] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Grammar.params [propext] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Grammar.builtin_name [] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Grammar.helper_name [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Grammar.numeric [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Grammar.build_spelling [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Grammar.Spelled.original [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Interpretation.select_eq [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Similar.symm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.grammar [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.packets [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.issue_success [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.Receipt.sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.replay [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.inverse_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.input_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.checked_outputs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.quotient_witness [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.keyChecks [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.compact_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.checked_keys [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.readG2_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.readG2_point [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.negative_point [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.analyze_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.empty [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.immutable [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.args_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.stmts_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.Represents.zip [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.Binds.restore [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.Binds.setMany [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.Binds.outputs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.joinVars_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.merge_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.join_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.onTrue_pos [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.onTrue_neg [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.unary_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.binary_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.ternary_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.read0_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.read1_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.call_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.ret_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.revert_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.gas_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.pop_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.check_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.Checked.parsed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.lift_block [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.lift_lookup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.resolve [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.found [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.operate_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.expr_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.loop_start [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.block_normal [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.loop_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.load_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.store_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.byte_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.copy_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.calldata_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.move_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.hash_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.blocked_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.ExprSound.step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.ExprSound.one [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.ExprSound.halt [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.StmtSound.step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.StmtSound.stops [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.writes_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.switch_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.stmt_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.next_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.Active.step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.Covers.stops [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.Covers.trim [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.Covers.recover [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.Codec.decode_encode [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.Codec.decode_iff [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.Codec.injective [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.Codec.unique [] native []
#assert_axioms Midfall.CheckedGenerator.Request.Codec.trailing [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.Codec.truncated [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.Codec.unknown_kind [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.Codec.unknown_rotation [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.Codec.rotation [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.Codec.adviceQuery [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.generate_encode [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.check_encode [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.refused [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.generate_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.check_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.files_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.exact_files [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.accepted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.certified_compiler [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.pair [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.Codec.expression [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.Codec.unknown_expression [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.decode_encode [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.decode_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.injective [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.accepted_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.trailing [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.incomplete [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.truncated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.written [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.wrong_magic [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.unknown_version [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.optimized_encode [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.optimized_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.optimized_files [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.optimized_exact_files [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.optimized_certified [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.checked_optimized [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.optimized_pair [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.Codec.key [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.Codec.payload [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.Codec.natural [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.Codec.natural_padding [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.Codec.integer [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.Codec.word [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.Codec.scalar [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.Codec.noncanonical_scalar [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.Codec.g1 [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.Codec.publicExponent [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.Codec.list [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.Codec.array [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.Codec.utf8 [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.Codec.unknown_option [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.Codec.unknown_bool [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Request.Codec.system [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.signatures_hoist [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.lookup_signature [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.lookup_occurs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.unique_binding [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.lookup_result [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Resolved.helper [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Resolved.operation [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Builtin.actual [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Builtin.enabled [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Builtin.enabled_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Ctx.Good.root [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Ctx.Good.enter [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Ctx.Good.next [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Ctx.Good.fn [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Ctx.Good.finish [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Ctx.Good.initialized [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Ctx.Good.not_captured [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Read.similar [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Region.similar [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.LinkedScope.symm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.LinkedEnv.symm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Similar.linked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.LinkedScope.find [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.LinkedEnv.lookup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Resolved.statements [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Resolved.block [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Resolved.committed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Valid.probe_exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Valid.first_exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Valid.second_exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Checked.key_exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Valid.assembly [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Valid.invoke [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Valid.smoke [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Valid.construct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Checked.calls [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Checked.constructors [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Checked.key_body [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Checked.key_init [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Checked.key_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Checked.pairs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.moved_back [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.zeros_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.set_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.writes_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.return_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Similar.step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Similar.iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.zip_left [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Site.valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.RootRead.valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Subexpr.valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Resolved.sites [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Resolved.reads [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Resolved.identifier [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Resolved.noCapture [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.write_other [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.write_same [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Resolved.writes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.permissions [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.permissions [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.scope_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.checked_scope [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Optimized.exact_files [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Text.rendered [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Text.direct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.stage_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.parse_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.direct_witness [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Text.decimal_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Text.number_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Text.num_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Text.ident_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Text.block_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.frame_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.membership [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.attested_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.attestation [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.repr_point [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.encodings_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.fingerprintPreimage_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.fingerprint_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.decode_encode [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.decode_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.injective [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.truncated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.trailing [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.unknown_version [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.disjoint [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.refuse_test [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.refuse_as_test [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.frame_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.attested_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Denotes.functional [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.vm_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.direct_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.vmCounts_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Point.parse_iff [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Point.neg_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Point.codec [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.laws [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.baseKey_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.directKey_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.vmKey_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.check_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.files_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.refusal [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.canonical [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.produced [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.typed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.memory [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.scope [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.named [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.equivalent [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.certified [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.decoded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.method [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.common [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.from_prefix [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.canonical [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.optimized [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.abi [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.boundary_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.probe_guard [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.main_guard [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.clear [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.fail_guarded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.spill_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Permissions.high [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.args_length [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Read.outputs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Resolved.builtin_enabled [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Resolved.helper_ready [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.SourceAPI.paid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.SourceAPI.unknown [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.SourceAPI.short [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.SourceAPI.malformed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.SourceAPI.getters [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.SourceAPI.build [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.SourceAPI.authorized [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.SourceAPI.dispatch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.SourceAPI.calls [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.SourceAPI.total [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.SourceAPI.terminates [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.SourceAPI.runtimeAfter [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.SourceAPI.gettersAfter [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.SourceAPI.callsAfter [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.SourceAPI.anyValue [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.SourceAPI.execute [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Spine.afterAll [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Region.enter [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.continuation [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Region.continued [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.block_exit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.function_exit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Lookup.Initialized.iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Lookup.Deployment.iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.SourceAPI.keyInit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.SourceAPI.keyState [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.SourceAPI.keyRun [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.SourceAPI.keyBytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.SourceAPI.constructorResult [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.SourceAPI.constructorTotal [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.SourceAPI.install [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.SourceAPI.pairedRaw [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.SourceAPI.pairedTotal [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.SourceAPI.initialized [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.SourceAPI.deployArgs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.SourceAPI.deploy [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.SourceAPI.deploySuffix [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Checked.sourceAPI [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.SourceAPI.lowered [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.SourceAPI.iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.SourceAPI.transfer [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Builtin.actual [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Builtin.enabled [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.Builtin.enabled_iff [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.write_other [propext] native []
#assert_axioms Midfall.CheckedGenerator.Scope.write_same [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.lookup_occurs [propext] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Digest.blockHash_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Text.template [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Text.constants_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Text.table_reduced [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Text.hex_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Text.pad_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Text.pointer_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Text.row_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Text.table_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Text.split_ofList [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Text.split [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.runVM_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.runDirect_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.build_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.source_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.generate_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.check_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.refused [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.exact_files [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.certified_compiler [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.accepted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Denotes.injective [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.encodable [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.attested_of_success [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.attested_of_success [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.complete [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.optimized_complete [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.full_domain [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.generateOptimized_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.checkOptimized_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.optimized_exact_files [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.optimized_certified [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.checked_optimized [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.pair [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.optimized_pair [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.optimize_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.optimized_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.frame_valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.frame_valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.response_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.attested_response [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.oracle_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.oracle_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.protect_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.verify_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.protected_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.stamped_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.release_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.compile_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.checkPayload_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.environment_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.checkDirect_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.checkVM_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.certified_compiler [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.emit_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.check_exact [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.check_files [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.agreement [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.Evidence.unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.Evidence.api [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.Evidence.checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.Evidence.deploy [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.Evidence.after [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.Evidence.iff_native [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.inlining [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.execute [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.Execution.observe [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.installed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.deploy [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.Job.Denotes.unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.Job.inspected [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.bundled [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.Job.compile_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.issue_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.Receipt.sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.Receipt.exact_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.Receipt.publicTest [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Codegen.Receipt.ceremony [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Replay.number_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Replay.binary [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Replay.arithmetic_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Replay.read_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Replay.write_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Lift.enters [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Lift.finds [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Lift.sets [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Lift.step [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Lift.stmts [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Lift.closed [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Lift.externals [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Lift.permitted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Replay.binding [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Replay.invoke_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Replay.expression_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Replay.arguments_ok [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Replay.condition_ok [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Replay.sound [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Replay.bound_input [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Replay.bound_output [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Replay.progress [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.checkSource_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Bound.parsed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Bound.named [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.parse_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Bound.transfer [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Replay.effect_ok [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Replay.enter_ok [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Replay.loopStart_ok [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Replay.branch_ok [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Replay.select_ok [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Replay.statement_ok [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Replay.sequence_ok [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Replay.iteration_ok [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Window.word_eq_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Window.Matches.fixed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Window.Fixed.load [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Window.Fixed.matches [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Window.Fixed.read [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Window.Fixed.store [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Frame.trans [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Frame.store [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.Pinned.field_root [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.decode_of_encoding [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.encoding_of_decode [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.vkLoading_tail [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.hasHelpers [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.checked_helpers [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.definitions [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.configure_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.qConfig [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.dConfig [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.consistent_outputs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.direct_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.qvm_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.same_image [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.qSeals [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.dSeals [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.test_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.next_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.copies [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.copy_words [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Ports.Fits.compact [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Ports.Fits.expand [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.tag_exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.pack_exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.return_exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.finish_exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Writes.trans [] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Writes.load [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Writes.append [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.moved_writes [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.moved_load [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Copy.step [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Ended.pre [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Ended.world [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.word_read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Packed.payload [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.packed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Plain.idx [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Pointer.compact [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.load [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.store [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.one [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.word_nat [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.word_add [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.word_shift [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Ports.Fits.word_in_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.Carry.trans [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.Carry.of_outside [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.Away.sub [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.increment [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.post_lt [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.finish_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.coordinate_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.call_sentinel [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.run_post [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.run_coord [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.call_coord [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.Carry.of_words [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.Carry.linear [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.scalar_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.frame_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.valid_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.issue [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.result_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.issued_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.invoke_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.invoke_total [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.components [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.fixed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.decode_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.single_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.collapse_pair [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.Persistent.preserve [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.Val.bind [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.Val.assign [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.Val.pop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.packed_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.pack_two [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.run_packing [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.call_packing [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.Point.width [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.origin_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.zero_affine [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.affine_decode [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.point_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.run_affine [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.run_branches [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.run_point [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.raw [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.decoded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.Raw.point [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.call_point [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.split_radix [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.split_words [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.unpack_lt [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.shifted_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.packing_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.body_low [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.body_cross [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.body_high [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.seven [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.run_shift [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.call_shift [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.put_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.put_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.put_outside [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.Val.store [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.zeros [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.affine [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.qKey_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.dKey_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Text.checkedKey_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Parse.StmtOK.switch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Parse.StmtOK.function [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Parse.read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Parse.Statements.cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Parse.StmtOK.effect [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Parse.lit_token [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Parse.name_of_builtin [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Parse.Bound.after [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Text.replace [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Batch.seed_read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Batch.message_out [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Batch.message_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Batch.Live.after_tag [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Batch.Live.bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Batch.valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Batch.Verified.halt [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Batch.Verified.result [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Batch.evaluated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Batch.Read.check [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Batch.paired [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Batch.record_read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Batch.scale_call [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Batch.add_read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Batch.swap [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Batch.add_call [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Batch.mix_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Batch.mix_other [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Batch.correct_zero [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Batch.run_hash [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Batch.run_challenge [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Batch.store_read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Batch.append_copy [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Batch.run_request [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Batch.run_mix [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Batch.write [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Batch.run_pack [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Batch.checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Batch.step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Batch.execute [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.verify_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.plain [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.agrees [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.prepared_decode [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.metadata_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.encoding_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.placement_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.profile_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Profile.supported [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.wire [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.prepare_messages [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.encoded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.transport [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.preimage [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.checkMath_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.no_shadow [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.available [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Executed.opened [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Arithmetic.effects [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Arithmetic.delivers [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Arithmetic.native [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Arithmetic.correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.checkCaller_sound [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.callBody_hoist [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.fresh_free [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.fresh_clear [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.responds_unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.responds_quiet [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.responds_gas [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.calls_functional [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.extends_calls [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.open_mono [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.lift [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.guarded_mono [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.uses_iff [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.check_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Certificate.transfer [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Answer.selector [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Answer.of_payload [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Certificate.answer [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.setup_exec [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.entry_exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.high_exec [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Enabled.guarded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Enabled.supports [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.handler_of_fail [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Handler.push [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Handler.lift [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.handler_exec [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.fail_exec [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.pass_exec [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.fail_guard [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.checkShell_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Shell.transfer [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.reject_exec [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.test_exec [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.compare_exec [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.memory_exec [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.size_exec [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.word_exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.words_exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.guards_exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Length.exact [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Request.bound [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.restored_writes [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.hydrate_exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.restored_frame [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.SameFrame.load [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.admit [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Includes.region [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Includes.fixed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Includes.live [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Includes.admit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Includes.restores [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.response_ret [propext] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.response_revert [propext] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Shell.responds_total [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Shell.response_trace [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Shell.response_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Shell.error [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Shell.wrong_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Certificate.responds [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Certificate.request [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.checkBody_sound [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Safe.total [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Trace.ended [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Trace.closed [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Trace.allowed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Trace.named [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Safe.closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Safe.named [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Evaluation.rejected_iff [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Evaluation.returned_iff [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.after_r [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.after_success [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.flagged_initial [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.result_true [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.accepted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.failed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.call_validator [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.left_body [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.run_left [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.lead_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.side_enable [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.right_body [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.right_end [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.run_right [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.prepared_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.prepared_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.Side.of_loaded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.Side.keep [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.Val.copy [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.Frame.key [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.Frame.digest [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.status [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.validation_of_sides [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.run_validator [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Lex.Exact.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Lex.Normal.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Parse.round_trip [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Parse.Statements.parseTokens [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Parse.Statements.readBlock [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Parse.verifier [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Parse.key [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Balance.built [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Balance.final_com [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Balance.multi [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.aligned [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.prep_wf [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.both_imply_batched [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.at_most_one [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.receive_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.receive_bad [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.caller_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.caller_bad [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.reject_world [propext] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.failure_world [propext] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Attempt.worldEq [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Attempt.normal [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Attempt.reverted [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.attempt [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.SizeOK.enough [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Valid.accepted [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Accepted.valid [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.size_eval [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.magic_eval [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.check_pass [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.check_fail [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.bool_and [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.equality [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.code_eval [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.pinned_eval [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.stale [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.gas_eval [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.call_permit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.invoke_op [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.invoke_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.received_eq [propext] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.received_frame [propext] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.received_outside [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.received_word [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.received_magic [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Unpacked.carry [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Elsewhere.above [propext] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Certificate.unchanged [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Result.carry [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Certificate.result [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.unpack_exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Unpacked.state [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Unpacked.frame [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Unpacked.outside [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Unpacked.bytes [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Unpacked.load [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Unpacked.expected [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Unpacked.selectors [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.Quotient.values [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.preserves_of_words [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.prepare_from [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Middle.deliver_values [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.cut [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.execute_exact [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.execute [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.head_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.shape_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.key_open [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.key_revert [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.key_unauthorized [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.KeyFacts.errVK [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.key_block_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.key_slice [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.key_block_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.keyFlag_step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.sizes_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.checks_open [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.checks_revert [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.key_matches [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.guard_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.guard_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.guard_mismatch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.copy_step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.header_word [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.header_exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.Carry.pcs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.pcsChecked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.Carry.of_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.Carry.parser [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.Carry.weights [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Accumulator.Carry.middle [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Lex.cut [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Lex.earlyCut [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Lex.Local.words_eq [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Lex.Local.Glyph.sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Lex.rich [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Lex.finish_header [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Lex.key_start [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Lex.key_scope [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Lex.segment [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Lex.initial [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Lex.front [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.qOutput_gen [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.dOutput_gen [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Lex.opening_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Lex.region [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Lex.scopeCheck [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Lex.eq_body [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Lex.verifier_scoped [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Lex.key_scoped [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Lex.Prefix.join [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Lex.Front.join [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Lex.Both.spelled [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Lex.Local.verified_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Lex.quickChunk [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Lex.staged [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.prefix_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.encodings_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.body_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.baseKey_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.stamp_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.lower_base [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.coherent [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.same_fingerprint [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.full_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.test_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.directKey_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.vmKey_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.vm_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.direct_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.test_vm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.test_direct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.lower_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.plan_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.test_plan_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.full_plan_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.Public.sums_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.Public.frame_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.Public.frame_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.Public.attested_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.Public.represent [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.Public.laws [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.Public.checkPayload_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.Public.environment_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.Public.fits_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.Public.admit_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.Public.assemble_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.Public.keyBody_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.Public.baseKey_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.Public.stamp_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.Public.vm_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.Public.direct_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.Public.lower_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.Public.plan_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.Public.pending_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.Public.pending_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.Public.pending_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.Public.reviewed_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.tau_snoc [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.tau_single [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.gather_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.summarize_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.test_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.test_get [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.test_matches [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.test_full [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.test_coherent [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.literal [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.optimized [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Engine.linearize [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Engine.inlined [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.lowered [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.assembled [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.planned [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Plan.supported [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.decoded_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.prep_result [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.linear_error [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.pcs_error [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.prepared [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.raw_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.malformed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.evaluated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Engine.query [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Engine.scalars [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Held.after [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.last_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.last_exact [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.after_weights [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.after_rows [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Shell.original [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Shell.numeric [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Network.run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Network.exact_at [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Available.next [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.qvm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.compute [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.external_effect [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Engine.run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Engine.every [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.accepted_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Accepted.supported [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.admit_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.fits_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.acc_eligible [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.loaded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.live_vk [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.live_evaluator [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.abi_open [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.abi_fail [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.helpers_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.live_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.low_mem [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.high_mem [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.reach_points [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.before_key [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.unauthorized_key [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.key_or_memory [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.preload_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.«prefix» [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.read_bindings [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.read_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.read_clear [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.read_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Shell.valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Shell.checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Shell.Checked.tokens [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Shell.unpinned [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.last_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.stages_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.after_linear [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.selected [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Selected.pin [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.file_roles [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Payload.unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.EntryEq.restored [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.EntryEq.admitted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Executed.unique [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.replayed [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Safe.above [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Safe.same [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Replay.Above.word [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Replay.Above.write [propext] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Replay.repeat_ok [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Replay.pure_ok [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Replay.mload_ok [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Replay.mstore_ok [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Verdict.unchanged [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Verdict.reject [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Verdict.success [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Verdict.payload [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Trace.verdict [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Safe.publicRun [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Safe.dispatch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Verdict.fresh [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Verdict.wrong_size [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.GasReady.ofFun [] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.calls_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Certificate.installed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Certificate.invoke [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Certificate.execute [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Certificate.permitted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Certificate.every [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Placed.linearize [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Result.finish [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Result.linearize [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Post.pre [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Replay.mimic [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Shell.total [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Shell.entry [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Shell.entryEq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Shell.model_trace [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Shell.model_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Shell.model_wrong_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Certificate.model [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Shell.trust [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Trace.raw [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Trace.unique [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Trace.named_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Safe.every [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Safe.oracle [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Safe.permissions [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.checkAt_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.checkInline_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.checkBlocks_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Shell.static_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Shell.dispatched [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Certificate.dispatched [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Shell.publicAPI [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.check_public [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Certificate.quotient [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Computes.every [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Scalars.from_read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.linear_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Lift.agrees_open [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Lift.unique [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Evaluator.Lift.same [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.table_constants [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.qKey_checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.dKey_checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.total_from [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Parser.recover_from [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.code_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.programChars [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.directQuotient_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.certified [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.q_entry [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.d_entry [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.helpers_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.accumulator_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.constructor_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.notice_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.locals_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.q_quotient [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.d_quotient [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.rowsQ [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.rowsD [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.opening_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.tail_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.preflight_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.preflight_source [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.vkLoad_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.transcript_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.q_scope [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.d_scope [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.unchanged_d [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.Ready.rendered [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.Rendered.parse [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.d_smoke [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.withSmoke [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.q_source [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.d_source [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.vmQuotient_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.oldLag_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.newLag_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.gates_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Text.joined [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Text.trailingChars [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Text.lagPatch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Text.helperChars [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Text.accChars [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Text.loadChars [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Text.lagChars [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Text.smokeChars [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Text.transcriptChars [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Text.pairChars [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Text.pcsChars [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Text.returnChars [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Text.noticeChars [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.generate_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.test_generate_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.full_generate_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.test_generate_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.full_generate_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.Public.compile_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.Public.pending_generate_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.Public.pending_generate_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.Public.pending_generate_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.Public.reviewed_generate_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Installed.withValue [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.dispatch_pinned [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Built.other [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.CallResult.terminal [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Built.calls [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.bad_accumulator [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.after_key [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.built [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.check_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.verified_files [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.can_sample [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.network [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Installed.atCall [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.availability [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Built.method [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Deploy.run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Deploy.run_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Deploy.install_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Deploy.canonical [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Deploy.key_mismatch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Deploy.quotient_mismatch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Deploy.failed_probe [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Deploy.decode_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Deploy.decode_canonical [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Deploy.ready [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Deploy.admit_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Deploy.admit_none [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Deploy.invoke_none [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Deploy.run_none [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Deploy.evaluate_none [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Deploy.address_loads [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Deploy.run_old [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Deploy.evaluate_old [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Deploy.installed_old [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Deploy.reverted_old [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Deploy.Run.unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Deploy.nonpayable [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Deploy.malformed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Deploy.after_pass [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Deploy.after_abort [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Shell.scan_old [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Shell.verifier_old [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Shell.checked_old [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Shell.detect_old [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Built.pair_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Built.initialized [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Built.after [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.after [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Shell.Checked.detected [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Shell.Checked.unique_pin [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.quotient_selector [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.selectors [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.quotient_suffix [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.dispatch_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.dispatch_method [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.dispatch_value [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.dispatch_build [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.dispatch_key [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.dispatch_evaluator [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Built.execute [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.execute [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Execution.observe [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.agreement [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.key_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.safe [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.inspected [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.KeyChecked.lookup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.KeyChecked.init [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.KeyChecked.deposit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Linked.key_guard [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Built.constructor_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Built.install_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.sequence_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.seq_normal [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.seq_halt [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Fits.keyFacts [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.method [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.invoke_pair [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.pair_runs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.pair_solidity [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.pair_accepts [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Execution.equivalent [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.generated_pair [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Engine.readFacts [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.decoded_rows [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.parse [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.native_plain [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.raw_plain [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Execution.plain [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.PlainExecution.accepts_encoded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.PlainExecution.observe [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.linked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.routines_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Routine.checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.power_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Built.parsed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Built.invoke_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Built.invalid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Built.malformed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Built.runtime [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.raw_method [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Built.raw [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.lowered_layout [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Built.layout [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.SameInput.native [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.common [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Built.method_of_encoding [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.decode_encode [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.decode_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.injective [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.accepted_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.trailing [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.truncated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.wrong_magic [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.unknown_version [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.unknown_setup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.refuse_test [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.refuse_ceremony [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.Input.frame_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.Input.Denotes.unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.Input.resolve [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.Input.Denotes.fields [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.Input.Denotes.laws [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.Denotes.unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.Denotes.laws [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.resolve [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.Input.Denotes.metadata [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.Input.Denotes.same [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.Input.Denotes.offset [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.Input.preflight_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.Input.inadmissible [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.Denotes.same [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.CompactDirect.ordinary [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.CompactDirect.selected [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.CompactDirect.fallback [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.CarriedExample.nonidentity [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.CarriedExample.instanceShape [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.CarriedExample.decoded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.CarriedExample.collapsed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.CarriedExample.inner [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.CarriedExample.batch_of_outer [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.CarriedExample.TranscriptCache.frozen_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.CarriedExample.shaped [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.CarriedExample.outer [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.CarriedExample.verdict [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.CarriedExample.accepted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.CarriedExample.rejected [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Site.value [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Site.Ready.address [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Site.Ready.accepted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Site.Ready.installed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Site.inline [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Built.start [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.start [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.start_inline [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.Input.generated_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.Input.generate_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.generate_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.bounded_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.bounded_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.bounded_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.exceeds [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.refused [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.generated_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.files_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.exact_files [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.CarriedExample.payload_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.CarriedExample.split [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.CarriedExample.size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.CarriedExample.distinct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.CarriedExample.encoded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.CarriedExample.method [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.CarriedExample.raw [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.CarriedExample.replay [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Lowered.base [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Evaluated.callee [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Built.callee [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Built.keyBytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Built.coherent [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.fingerprint [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.generate_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.emit_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.check_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.generated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.bounded_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.Certified.exact_files [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.Certified.execute [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.Certified.profile [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.Aligned.check [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.Aligned.agrees [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.directCompiled [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.q_pins [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.d_pins [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.q_emitted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.d_emitted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Insertion.inlined [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Insertion.verified [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.basis_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.sizes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.Fast.mul_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.Fast.point [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.Fast.action_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.Fast.pair_add [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.key [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.vk_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.points [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.blindCount_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.dimensionsOK_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Site.resolve [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Term.lower [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.lower_all [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Nodes.compile [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.gate_coverage [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.inline_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.refuse_external_direct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.recognize_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.base_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Advertised.change [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.BaseAdvertised.change [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.term_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.weight_pos [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.height_le [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Nodes.gate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.bad_site [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.bad_index [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.domain_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Domain.size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Domain.nz [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.counts_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.circuit_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Circuit.instances [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Circuit.blinding [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.queriesOK_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Built.api [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.Built.correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.certified_compiler [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.check_exact [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.check_files [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.check_plain [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.Bootstrap.two_pass [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.Bootstrap.correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.Bootstrap.TwoPass.calls [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.Bootstrap.TwoPass.start [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.Bootstrap.TwoPass.verify [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.Bootstrap.preview_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.Bootstrap.finalize_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.Bootstrap.finalize_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.Bootstrap.same_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.Bootstrap.generate_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.Bootstrap.generated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.Bootstrap.checked_files [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.Bootstrap.refusal [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.Bootstrap.pin_valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.Bootstrap.rendered [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.Certified.after [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.Certified.start [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.Certified.start_inline [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.install [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.Certified.same [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.Certified.agreement [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.ceremony_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.frame_valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.response_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.approved_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.approved_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.reviewed_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.DeciderRequest.reviewed_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Delivery.issue_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Delivery.Issued.bounded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Delivery.Issued.frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Delivery.Receipt.issued [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Delivery.Receipt.exact_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Delivery.Evidence.unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Delivery.Receipt.sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Delivery.Receipt.test [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Delivery.Receipt.ceremony [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Delivery.Evidence.files [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Delivery.Issued.bootstrap [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Delivery.Evidence.two_pass [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.codegen_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.base_of_measured [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.codegen [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.codegen_mathematical [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.Base.api [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.Base.after [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.Base.native [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.Base.start [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.codegen_start [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.Widened.api [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.Widened.after [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.Widened.start [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.request_start [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.delivery_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.delivery_of_measured [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.delivery [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.delivery_mathematical [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.Delivered.callee [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.Delivered.after [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.Delivered.native [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.Delivered.start [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.delivery_start [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.power_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.monomial_weights [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.power_lagrange [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.power_one [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.power_model [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.monomials_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.downsize_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.checkDownsize_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.retained_mismatch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.test_power [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.test_downsize [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.point_at [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.measured [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.Measured.typed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.Measured.attested [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.Measured.mathematical [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.Measured.consistent [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.of_mathematical [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.of_consistent [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.conditional_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.matches_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.exact_reply [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.Law.holds [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.concrete [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.substitution [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.changed_origin [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.missing [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.bad_reply [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.request_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.request_query [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.request_public [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.Measured.request [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.setup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.request_laws [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.Setup.point_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.Setup.consistent [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.widened [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.request_of_measured [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.request [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.request_mathematical [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.header_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.aligned_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.shared [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.Shared.checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.Shared.parameters [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.Shared.encodings [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.pairing_base [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.Shared.commitments [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.Shared.frames [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.Shared.domainLE [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.scaled_mismatch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.generator_mismatch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.reverse_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.WidenedWitness.compressed_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.WidenedWitness.wire_flat [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.WidenedWitness.call_flat [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.WidenedWitness.Hash.at_words [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.hash_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.call_sizes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.packet [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.changed_packet [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.WidenedWitness.calldata [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.WidenedWitness.decode [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.WidenedWitness.Counts.layout [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.WidenedWitness.Wire.encoded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.CarriedExample.admit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.CarriedExample.admissible [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.CarriedExample.sameCount [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.CarriedExample.compactGenerated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.CarriedExample.Sort.replacement [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.Fast.readN_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.Fast.memoized [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.accelerated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.preparedFast [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.parsed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.admissible [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.Fast.memo_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.Fast.eval_checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.accepted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.rejected [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.evaluation [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.Fast.scalar [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.Fast.quick_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.setup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.qvm_advertised [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.direct_advertised [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.optimized_advertised [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.right [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.positive [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.negative [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.verdict [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.insert_mem [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.insert_lt [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.tree_mem [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.tree_range [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.map_total [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.go_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Circuit.chunks [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Streams.noSelectors [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Streams.z_evals [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Streams.l_evals [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Streams.instances [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.ceil_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Circuit.sets [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Circuit.columns [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Circuit.committed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Circuit.ordinary [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Circuit.selectors [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Circuit.fits [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Streams.checks [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Circuit.counts [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.counts_bool [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Circuit.initial [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Initial.fits [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Initial.protocol [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Initial.meta [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Initial.bounded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Initial.validated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Circuit.metadata [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Circuit.raw [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.BaseAdvertised.admissible [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Advertised.admitted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Streams.multiplicities [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Streams.helper_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Streams.trash_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Streams.accumulator_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Streams.set_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Streams.last [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Streams.disjoint [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Streams.opened [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.bumps [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.remap [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.max_phase [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Queries.phases [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.literal [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Circuit.bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Circuit.shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.BaseAdvertised.profile [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Legal.placement [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Advertised.preflight [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.carried_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Suffix.supported [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Advertised.accepted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Circuit.protocol_of_valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Streams.lookupCommitments [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Streams.helpers [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Streams.quo_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Streams.length_commitments [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Streams.nonquotient [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Streams.grouped [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.base_receipt [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.widened_receipt [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Manifest.Ordered.append [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Manifest.numbered [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Manifest.position [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Manifest.main [propext] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Manifest.selector [propext] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Manifest.from_parts [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Manifest.ready [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Manifest.qvm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Manifest.direct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Manifest.vm_ready [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Manifest.direct_ready [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Manifest.base [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Manifest.widened [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Preview.model [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Preview.generated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Preview.unpinned [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Preview.same_input [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Preview.vm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Preview.evaluator [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Preview.source [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Preview.bootstrap [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Reports.base_manifest [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Reports.base_inspection [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Reports.delta [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Reports.widened_manifest [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Reports.widened_inspection [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Setup.consistent [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.BaseAdvertised.coherent [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.disclosed_input [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.BaseAdvertised.point [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Advertised.positive [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Advertised.attested [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Advertised.model [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Streams.indexed_len [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Streams.indexed_fst [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Streams.indexed_snd [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Streams.z_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Streams.lookup_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Streams.z_reads [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Streams.z_sources [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Streams.lookup_reads [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Streams.lookup_sources [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Streams.length_evals [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Streams.length_pcs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.readHeader [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.verifier [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.parse [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.fallback [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Streams.validated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.Shape.bounds [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.Shape.length_bounds [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.base_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.base_shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.Shape.fixed_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.Shape.perm_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.Shape.size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.base_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.le48_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.fpLittle [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.fpBig [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.size_g2 [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.g1 [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.g2 [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.commitments [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.entries [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.direct_shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.direct_sections [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.direct_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.fill_step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.fill_many [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.fill_insert [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.fill_finish [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.putWords_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.preimage_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.preimage_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.fingerprint_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.fingerprint_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.header_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.scalars [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.points [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.payload_valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.forVk [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.const_offset [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.program_offset [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.const_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.program_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.payload_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.constructor_valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.Sections.layout [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.Sections.size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.Sections.validate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.Shared.separate_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.Shared.complete [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.Shared.sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.Shared.at_most_one [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.Shared.execution [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.joint_start [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.Poseidon.changed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.Poseidon.changed_point_rejected [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.Poseidon.wrong_basis_rejected [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.Poseidon.mismatched_keys [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.Poseidon.switched_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.Poseidon.replies [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.Poseidon.fabricated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.compact_leaf [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.checkKeys_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.pairCheck_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.canonical_setup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.coherent_of_answer [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.Widened.joint [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.Delivered.joint [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.Joint.full [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.Joint.recheck [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.Joint.leaf_receipt [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.multiple_injective [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.product_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.no_reply [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.changed_point [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.changed_basis [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.changed_sum [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.changed_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.reject_zero [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.forged [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.malformed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.negative [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.absent [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.no_query [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.changed_endpoint [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.anonymous [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.Poseidon.closed_setup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.Poseidon.meaning [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.Poseidon.exact_query [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.Poseidon.attestation [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.Poseidon.base_generation [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.Poseidon.widened_generation [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.Poseidon.outer_advertised [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.Poseidon.common [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.Poseidon.check_keys [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.Pair.domains [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.Pair.closed_at [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.Pair.leaf_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.Pair.decider_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.Pair.headers [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.Pair.common [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.Pair.downsized [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.Pair.frames [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.Pair.joint [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.Pair.closed_pair [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.report_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.separate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.wide_input [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.wide_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.wide_denotes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.wide_setup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.Closed.valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.Closed.external [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.Closed.attested [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.Closed.wide_attested [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.Closed.wide_generate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.Closed.wide_coherent [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Production.PublicTest.Closed.both [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.WidenedWitness.G2.ops_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.WidenedWitness.G2.mul_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.WidenedWitness.G2.frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.External.legal [propext] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.External.advertised [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.External.read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.External.denotes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.External.publicFrame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.External.pinned_encodings [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.External.same_native [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.External.opposite [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.External.pinnedCounts [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.External.replay [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.counts [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.circuit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.encodings [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.scalar_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.s_coordinates [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.publicPoint_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.parameter_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.exported [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.WidenedWitness.image_pin [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.WidenedWitness.site_ready [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.WidenedWitness.placement_ready [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.WidenedWitness.pin_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.WidenedWitness.keep_pinned [propext] native []
#assert_axioms Midfall.CheckedGenerator.WidenedWitness.backend [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.WidenedWitness.replay_of_generated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.WidenedWitness.replay_of_packets [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Source.Key.exec_source [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Source.Key.deployment_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Source.Key.deployment_checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Solidity.PublicAPI.sourceKeyBytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Scope.SourceAPI.sourceKeyBytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.qvm_advertised [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.direct_advertised [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.optimized_advertised [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.pair [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Example.from_build [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.pair [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.from_build [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Sample.both [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.set_flag [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.common_point [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.loop_next [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.loop_start [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.set_add [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.let_calldata [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.LimitsV1.circuit_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.LimitsV1.advertised [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.LimitsV1.too_long [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.LimitsV1.base_refuses [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.LimitsV1.widened_refuses [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.LimitsV1.edge_case [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.LimitsV1.key_saturation [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.WirePlan.row_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.WirePlan.step_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.WirePlan.lookup_read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.WirePlan.scheduled [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.WirePlan.exact_offsets [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.WirePlan.total_g1 [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Comment.decimal [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Comment.line [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Piece.segment [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Piece.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.literal [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.hex [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.padded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.decimal [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Numeral.emit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.identifier [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.name [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.operator [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Piece.replicate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.WirePlan.advance [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.WirePlan.advance_repeat [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.WirePlan.bump_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.WirePlan.read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.WirePlan.take_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.WirePlan.buffer_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.WirePlan.proof_end [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.WirePlan.transcript [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.WirePlan.static_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.WirePlan.word_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.WirePlan.top_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.codecs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Advertised.vkCircuit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Advertised.vkValid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.BaseAdvertised.vkValid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Advertised.vkBase [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.BaseAdvertised.vkBase [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Advertised.vkDirect [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.BaseAdvertised.vkDirect [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Advertised.fingerprint [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.BaseAdvertised.fingerprint [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.outstanding_mono [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.outstanding_lt [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.ranked_classes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.ranked_uniform [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.ranked_two [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.gap_lt [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.ranked_growth [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.EqualSize.len [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.EqualSize.memory [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.EqualSize.data [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.EqualSize.memoryFor [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.EqualSize.metaFor [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.EqualSize.step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.EqualSize.stable [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.padded_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.packed_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.fill [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.fill_consts [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.fill_program [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.standard [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.attempted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.replay [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.qvm_replay [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.materialize [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.finalize [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.packed_words [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.packed_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.unpack [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.remaining_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.Ranked.loop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.Ranked.reserved [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.Ranked.generated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.zeroed_empty [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.zeroed_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.zeroed_shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.zeroed_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.fits_packed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.qvm_shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.qvm_sections [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.zeroed_equal_written [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.zeroed_equal_qvm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.checked_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.written_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.External.distinct_verdicts [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.External.replay_pinned [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.External.provisional_model [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.External.model [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.F1.External.issue [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Initial.data [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Initial.data_at [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Initial.commitments [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Initial.evals [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Initial.top_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Allocation.walk_all [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Allocation.unlock [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Allocation.unlock_lookup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.addresses [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.groups_free [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.ec_nodup_of_counts [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Site.complete [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.lookup_points [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.sigma_points [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.intro_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Phase.fields [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Phase.qfields [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Clear.challenge [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Phase.g1 [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Phase.lookups_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Band.walk [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Site.path [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Site.Fits.run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.public_for [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Site.reserve [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Site.safe [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Site.spared [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Phase.join [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Phase.cut [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Site.whole_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Site.q_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Layout.as_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Layout.memory [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Layout.memory0 [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Layout.mk [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.placed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.aligned [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.impl [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Good.putSets [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Fits.assembled [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.first_suffix [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.skip_all [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.first_right [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.first_both [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.first_same [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.ec_true [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.ecLaw [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.first_mem [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.first_push [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.old [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.new [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.first_nd [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.first_le [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.pos_lt [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.pos_keep [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.pos_push [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.pos_inj [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.pos_find [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.pos_absent [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Good.get [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.insert_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.table [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.put [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.find [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.at_index [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.each [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.traverse [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.fold [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.consume [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.first_pass [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.intermediate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.equiv [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.count [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.onKey_mem [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.nd_map [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.sub_inj [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.row_nd [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.fits [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.row_push [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.missing [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.fresh_index [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.sort_perm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.sorted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.set_of_one [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.row_unchanged [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.rows_old [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.rows_new [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.seek [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.current [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.located [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Layout.step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Layout.stable [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Layout.raw_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.coefficients_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.gate_pool_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.table_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.Shape.runtime [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.Shape.source [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.direct_runtime [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.direct_source [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.frozen_standard [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.frozen_meta [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.frozen_attempt [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.ranked_frozen [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.generated_frozen [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.image [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.table_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.drop_table [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.slice_words [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.direct_carried [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.qvm_consts [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.qvm_program [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.program_capacity [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.section_bounds [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.payload_at [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.pinned [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.Relative.aligned [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.Relative.read_window [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.Relative.operand_check [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Advertised.vkQvm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.BaseAdvertised.vkQvm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.carries [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.template [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.attempt_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.Relative.start_value [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.Relative.addr [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.Relative.layout [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.Relative.symbolic_cell [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.Relative.symbolic_operand [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.Relative.concrete_cell [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.Relative.width [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.Relative.fits [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.Relative.physical_address [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.Relative.same_cell [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.Relative.eval_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.Relative.frame_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.Relative.compact [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.Relative.produce_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.Relative.candidate_key [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.Relative.retained [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Vk.Relative.retry_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.prior [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.successive_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.distances_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.keys [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.keys_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.member [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.present [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.lookup_key [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.exact_key [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.index_lookup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.index_resolve [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.public_lookup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.public_resolve [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.relative_lookup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.literal_operand [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.literal_lookup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Narrow.fit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.assigned [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Index.bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.advice_index [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.fixed_index [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.instance_index [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.index [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.Dense.distinct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.Dense.target [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.at_cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.subset [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.hits [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.Dense.positions_distinct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.Dense.unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.table_mem [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.Dense.lookup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.Dense.has_gap [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.Dense.gap_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.Dense.gap_shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.member [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.binding_cell [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Relocated.addressed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.public_address [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.allocation [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.relative [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.absolute [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.selector_flag [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.ready_relative [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.ready_absolute [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Ready.at [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Ready.resolved [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.mem_site [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.advice_slot [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.instance_slot [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.fixed_slot [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.simple_query [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.distinct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.column_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.target_mem [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emitted.nil [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emitted.cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emitted.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.emitted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.blocks [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.gateCount [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.stream_of_direct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.stream [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Stream.resolved [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Stream.length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.Dense.get_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.Dense.map_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.Dense.planned [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.tails_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.gaps_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.Dense.shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.bounded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.candidate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.Dense.upper [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.gap_le [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.tail_le [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.Dense.gap_for [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.depth_pos [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.scalar [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.typed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.Dense.valid_gaps [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.tail_at [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Allocation.pairs_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Allocation.walk_nil [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Allocation.walk_cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Allocation.walk_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Allocation.get_here [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Allocation.set_here [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Allocation.write_lookup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Allocation.lookupSuffix [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Allocation.lookupWritten [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Allocation.column_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Allocation.columns_lawful [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Allocation.domain [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Allocation.fresh [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Allocation.writes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Allocation.write_map [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Allocation.fresh_queries [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Allocation.query_walk [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Allocation.visit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Allocation.trashWritten [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Allocation.helpersWritten [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Allocation.data_exact [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Allocation.write_z [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Allocation.zLength [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Allocation.zPrefix [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Allocation.zWritten [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.repairFor_pos [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Weights.emit_pos [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Closing.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.cutClosed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.lookClosed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Hits.slice [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Hits.helper [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.hits [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.built [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.taken [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Origin.fits [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Site.pointCheck [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Site.raw_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.scratch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.scratch_space [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.shape_of [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.fits_of [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Origin.layout [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Origin.protected [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.upper [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.get_shared [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Planned.transcript [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Hits.weights [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Planned.weights_fit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.z_mem [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.zp [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Available.answered [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Available.count [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.mapped [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.not_identity [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.answer [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.slotLaw [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.untag [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.multi_flat [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.all_tags [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.numbered [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.tagged [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.multi_tagged [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.recorded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.injective [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.advice_link [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.committedInstance_link [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.fixed_link [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.common_link [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.lin_link [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.form [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.z_all [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.l_all [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Form.links [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Form.available [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.z_locations [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.consecutive [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.inspected [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.replaced [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.word_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.word_list_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.compared [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.across [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.of_advice [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.of_inst [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.of_fixed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.logical_order [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.times [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.count_perm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.no_extra [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.last_block [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.flat_single [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.of_perm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.of_lookups [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.of_trash [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.of_sigma [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.found [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.sigma_point [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.helpers [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.l_widths [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.index_map [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.indexed_at [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.project [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.tags_equal [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.aligned_key [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.projection [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.link [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Available.proper [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Available.single [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.instance_slot [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.needed_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Form.ordered [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Form.width [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Form.sized [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Form.reserved [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.reservation [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Scan.chosen [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Scan.empty [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Scan.next [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Scan.pos_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Scan.find_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Scan.group_at [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Scan.collision [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Scan.entries [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Scan.add [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Scan.replace [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Scan.step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Scan.replay [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Scan.repeat_fails [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.rows_nd [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Banded.more [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Uniform.start [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.z_uniform [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.l_uniform [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Scan.repeat_slot [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Scan.width_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Scan.count_nonempty [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Scan.count_none [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Scan.first_map [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Scan.pos_map [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Scan.hit_map [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Scan.count_map [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.lookup_at [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.mult_link [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.acc_link [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.helper_link [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.trash_link [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.z_link [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.classify [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.adv_uniform [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.inst_uniform [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.fix_uniform [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.tr_uniform [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.perm_uniform [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Form.unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Form.number [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.layout [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.z_only [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.z_before [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.z_after [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.partition [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.rearrange [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.ZData.two [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.ZData.late [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.ZData.zRow [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.ZData.key_pass [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.ZData.key_after [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.ZData.select_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.ZData.row_mem [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.ZData.other [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.ZData.per_key [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.ZData.perm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.ZData.equivalence [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.ZData.early [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.ZData.final [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.ZData.symbols [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.ZData.z_symbols [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.ZData.single_reverse [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.ZData.rotations [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.ZData.rotation_after [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Assembly.external [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Assembly.compact [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Assembly.direct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Assembly.placement [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Assembly.key [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.assembly [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.small [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Limits.challenge [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Limits.reply [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Limits.smoke [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Limits.at_end [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Limits.smoke_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Limits.trace [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Limits.trace_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Constants.standard [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Constants.early [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Constants.ending [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Constants.text [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Constants.pin_fields [propext] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Constants.before [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Constants.header_words [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Constants.Readable.prefix [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Constants.Readable.inlining [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Constants.notice_read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Constants.errors_read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Constants.Late.left [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Constants.Late.right [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Constants.late [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Constants.direct_lines [propext] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Constants.Late.direct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Limits.gas [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Limits.minima [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Assembly.fits [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Section.row [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Section.lf [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Section.print [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Key.of_named [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Key.qvm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Key.direct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Key.constants_all [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Key.groups_all [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Key.fixed_safe [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Key.perm_safe [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Key.Lines.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Key.payload [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Key.finish [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Key.append_body [propext] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Key.parse [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Key.scope_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Key.leading [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Key.annotate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Key.final_note [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Key.setup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Key.finish_lines [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Key.stores_append [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Key.point_size [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Key.cells_body [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Key.source [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Constants.calldata [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Constants.keyMemory [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Constants.challenges [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Constants.evaluations [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Constants.scratch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Constants.commitments [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Constants.gas [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Constants.carry [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Assembly.readable [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Assembly.expected [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Assembly.parameters [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Assembly.keyLayout [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Constants.key [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Constants.evaluator [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Constants.raw_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Constants.rendered [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Rows.marked_declaration [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Rows.join [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Rows.read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Rows.value [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Rows.declaration [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Section.checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Section.join [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Section.line [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Section.marked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Section.build_fields [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Section.build [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Constants.builtin [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Constants.Capital.constant [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Constants.Capital.series_name [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Constants.series_injective [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Printed.early [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Printed.nat [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Printed.hex [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Printed.two [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Printed.full [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Offset.printed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Offset.add [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Offset.sub [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.labels_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.relative_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.data_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.no_callbacks [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.package_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.plan_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.compile_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.markers_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.ranges [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.exact_of [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Exact.items [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Exact.enabled [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Exact.trace [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.first_after [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.two_after [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.four_after [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.four_offset [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.literal [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.push_effect [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.memory [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.neg [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.add [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.mul [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.decode_at [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.stop_main [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.stop_selector [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Encodes.decode [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Diagnostics.corrected_key [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Diagnostics.digest [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Diagnostics.names_degree [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Diagnostics.domain [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Diagnostics.same_polys [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Diagnostics.same_terms [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Diagnostics.same_blind [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Diagnostics.queries [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Diagnostics.terms [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Diagnostics.dimensions [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Diagnostics.circuit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Diagnostics.labels_base [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Diagnostics.labels_wide [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Diagnostics.absent [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Diagnostics.obstruction [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.position [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.project [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.projected_main [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.source [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.name_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.valid_names [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.zip_mem [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.Dense.valid_names [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.Dense.named [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.Dense.pattern [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.Dense.mark [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.Dense.marked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.written [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.labels [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.linked_of [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.unmodified [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.linked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.Linked.size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.Linked.gates [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.Linked.all_targets [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.Linked.schedule [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.Linked.callback [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.projected [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.nth [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.manifest [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.validated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Diagnostics.size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Diagnostics.unchanged [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Diagnostics.complete [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Diagnostics.prior [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Diagnostics.appended [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Diagnostics.total [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Diagnostics.applied [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Diagnostics.idempotent [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Diagnostics.target [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Diagnostics.lower [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Diagnostics.compiled [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Diagnostics.compile [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Diagnostics.equations [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Diagnostics.same_expressions [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Diagnostics.degree [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Octets.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Octets.cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.two_width [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.four_width [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.exact_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.exact_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.first [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.later [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.read_two [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.read_four [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.read_const [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.code_at [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.regular_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.perm_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.lookup_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.trash_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.preserved [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.validate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.ordinary [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.reflexive [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.ordered [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.actual [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.Dense.target_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.template [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.scheduled [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.count [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.selected [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.callback [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.singletons [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.expanded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.numbered_position [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.counts [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.Counts.length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.lookup_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.lookup_pos [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.permutation_pos [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.families [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.bounded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.sizes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.Sizes.power [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.Sizes.callbacks_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Trace.Sizes.target [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Diagnostics.bind [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Diagnostics.visited [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Diagnostics.first [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Diagnostics.gate_visit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Diagnostics.successful [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Diagnostics.parts_preserved [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Diagnostics.planner_preserved [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Diagnostics.original_rejects [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Arithmetic.planned [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Arithmetic.generated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Arithmetic.old [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Arithmetic.checked_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Arithmetic.relative_plan [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Arithmetic.physical_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Bind.ts_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Bind.segment_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Bind.cell_addr [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Planned.middle [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.return_safe [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.native_chunks [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.plus_sum [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.chunk_counts [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.native_prefix [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.native_scalars [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.before [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.all_counts [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.at_one [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.same_trace [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.native_width [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.native_exact [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.native_check [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.single_width [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.SitesV1.refused [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.SitesV1.only_valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.SitesV1.wrap_valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.SitesV1.only_site [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.SitesV1.wrap_site [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Anchors.link [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Anchors.pins [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Assembly.anchors [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.fixed_zero [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.assembled [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Built.bases [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.pin_size [propext] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Constants.fixed_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Constants.direct_titles [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Constants.titles [propext] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Constants.Space.valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.no_direct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.runtime [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.available [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.suffix [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.generated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Published.consistent [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Pinned.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Pinned.common [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Pinned.join [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Pinned.start [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Pinned.same [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Pinned.fixed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Pinned.Segment.join [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Pinned.Start.join [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Pinned.Start.front [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Constants.standardWidth [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Constants.Readable.scope [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.map_sizes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.native_chunks [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.zipped [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.perm_width [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.arities [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.bytes_cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.bytes_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.capacity [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.run_cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.run_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Body.one [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Body.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Body.width [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Body.decode [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Body.scan [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Body.walk [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Body.execute [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.constants_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.tree_weight [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.tree_depth [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.weighted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.byte_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.fold_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.emit_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.gate_pool [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.marker_pool [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.marker_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.program_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.pool_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.length_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.marker_type [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.peak_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.peak_fold [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.stack_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.payload [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.candidate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.ready [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.limits [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.prepare [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Prepared.key_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.evidence [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Evidence.compile [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Evidence.checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Evidence.bounds [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.stream_congr [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Evidence.validate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Evidence.addressed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Placed.all [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Placed.left [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Placed.right [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Placed.head [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.footprint [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.supports [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Produces.literal [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Produces.load [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Produces.negate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Produces.sum [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Produces.product [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.produced [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.accepted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.packet_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.stop_fold [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.width_fold [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Safe.packetize [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.width_packet [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.scan_packet [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.safe_identity [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.expr_congr [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.slots_stable [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.moved [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.relative_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.rebase [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.marker_flag [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.safe_marker [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.sequence [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.assembled [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.check_stream [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.size_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Prepared.validate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Prepared.packet [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Prepared.addressed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Prepared.length_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Prepared.small [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.collector_active [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Opening.interprets_active [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Assembler.ready [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Bind.Seated.binds [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Bind.Seated.cells [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Bind.addressed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Bind.Seated.weights [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Bind.inputs_read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Bind.Seated.resolved [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Bind.Seated.fixed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Bind.Seated.fixed_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Bind.Seated.instance_public [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Bind.Seated.spills [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Bind.z_words [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Bind.l_words [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Bind.widths [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Guards.chunk_groups [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Guards.product [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Guards.Reader.lookupList [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Guards.compile [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Bind.Seated.compile [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Guards.Reader.expr [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Guards.reader [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Guards.Reader.trashList [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.addresses [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Frame.instance_one [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Frame.advice_one [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.scalar_ptr [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Frame.l_terms [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Frame.z_terms [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Frame.fixedRows [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Frame.leading [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.resolve [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Frame.available [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Frame.sigma_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Selectors.labels [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Selectors.labels_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.buckets [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Groups.limits [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Groups.width [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Catalog.insert [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Catalog.built [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.catalog [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Catalog.one [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Catalog.second [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Catalog.all [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Indexed.bounded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.key_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.entry_width [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.indexed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.maximum [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.sum [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.mass [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.tree_max [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.qterms [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.trace_max [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.final_max [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.update_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Indexed.sorted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.positioned [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.mapped_pairs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.pair_mem_left [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.pair_mem_right [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.pair_at [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.injective_on [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.of_set [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.source_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.sources [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.remapped [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.reordered [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.place [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.corresponding [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.rolled_limit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.limited [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.memory [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Planned.memory [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Carry.empty [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Carry.runs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Carry.no_tail [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Carry.shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Carry.carried [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.base_prototypes [propext] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.acc_prototypes [propext] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Envelope.ctor [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Envelope.local_ctor [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Envelope.pinned_ctor [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Envelope.constructor_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Envelope.constructor_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Envelope.body_append [propext] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Envelope.diagram [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Envelope.projected [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Envelope.pinned [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Envelope.local_only [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Envelope.recover_ext [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Envelope.recover_base [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Exit.domain_tag [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Exit.actual [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Exit.rows [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Exit.emitted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.fence [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Fenced.hex [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Fenced.dec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Helpers.runs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Helpers.cut [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Helpers.beginning [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Helpers.rest [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Helpers.emitted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Envelope.rows [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Envelope.cut [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Envelope.notice_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Envelope.abi_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Envelope.release [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Envelope.notice_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Pcs.Printed.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Pcs.Printed.flatten [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Pcs.Printed.flatMap [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Pcs.sub_chars [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Pcs.Printed.block [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Pcs.blocks [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Pcs.opening [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Pcs.piece [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Pcs.emitted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Smoke.names [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Smoke.recover [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Smoke.check [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Smoke.profile [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Smoke.bytes_cut [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Smoke.tokens_cut [propext] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Smoke.opening_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Smoke.middle_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Smoke.top_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Smoke.wide_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Smoke.one_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Smoke.two_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Smoke.published [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Smoke.inline [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Smoke.checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Smoke.chunks [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Smoke.correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.Supply.none [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.Bridge.enter [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.Bridge.fn [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.Bridge.loop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.Bridge.afterAll [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.name_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.seq_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.region_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.token_allowed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.offset_allowed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.allowed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.operand_model [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.accepted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.two [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.four [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.step2 [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.step4 [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.step2' [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.step4' [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.second [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.visit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.factors_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.factor [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.choose [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.power_flag [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.basic_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.initial [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.Total.bind [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.Total.pure [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.Total.observe [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.Total.project [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.Total.inspect [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.Total.lift [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.Total.modify [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.Total.expect [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.Total.ite [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.Total.map [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.Total.fold [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.next_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.reset_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.fresh_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.init_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.scalar_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.delta_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.generated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.base_generated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.wide_generated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.pcs_test [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.guards_test [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.invariants [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.Lowered.invariants [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.instance_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.evalAt_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.basic_core_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.template [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.lower [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.Lowered.selected [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.public_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.concrete [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.Concrete.read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.Concrete.instance_window [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.Concrete.public_allowed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.Concrete.construct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.fields [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.stack_room [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.Fields.capacity [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.fixed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.hasSpec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.token_read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.first_op [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.require_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.op_width [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.len [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.len_checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.decode [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.groups [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.chunked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Ref.interpret [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Ref.is_fold [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Ref.fold_exact [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Ref.identity_test [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Ref.slice [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Ref.checked_items [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Ref.item_walk [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Ref.certificate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Ref.prepared [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Ref.opcode [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Ref.length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Ref.live [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Ref.Sequence.loop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Ref.Sequence.identity [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Ref.stop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Ref.Sequence.walk [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Ref.Sequence.segment [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Ref.Preserved.refl [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Ref.Preserved.trans [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Ref.inserted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Ref.derive [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Ref.Replay.weaken [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Ref.Replay.constant [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Ref.Replay.add [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Ref.Replay.mul [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Ref.Replay.neg [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Ref.eval_load [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Ref.read_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Ref.identity [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Ref.permutation [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Ref.lookup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Ref.advance [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Ref.Step.konst [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Ref.Step.load [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Ref.Step.add [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Ref.Step.mul [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Ref.Step.neg [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Ref.Step.one [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Ref.Sequence.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.scaled_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.sum_terms [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.high [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.expression [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.fold_allowed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.identity_packet [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.item_packet [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.compiled [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.reads [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.site_mem [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.Reads.labels [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.term_labels [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.push [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.konst [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.load [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.neg [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.add [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.mul [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.main [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.selector [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.perm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.lookup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.Tick.one [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.Run.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.valid_byte [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.progress [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.Run.first_pass [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.walk_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.Run.second_pass [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.walks [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.Run.valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Spill.retained [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Spill.reserved [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Spill.ordered [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Spill.capacities [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.select_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.retained [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Release.total_of_relative [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.chosen [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.path [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Decider.pinned_path [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.arithmetic_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.Public.arithmetic_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.attempt_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Compact.Public.attempt_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Preview.arithmetic_unpinned [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Preview.same_method [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Addresses.moved [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Scratch.moved [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Origin.spill [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Origin.scratch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Origin.addresses [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Limits.trace_small [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.groupPartition [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.Spec.le_align [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.Spec.aligned [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.Spec.maxBound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.Spec.ceiling [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.Spec.space [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.Spec.range [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.Spec.ceiling_hi [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.Spec.max_mod [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.Spec.multiples [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.Spec.front_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.Spec.core_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.Spec.end_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.Spec.high_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.Spec.decoded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.model [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.trace_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.fixed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.raw_regions [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.relocated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.regions [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.Separate.ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.Separate.symm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.Slice.between [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.Slice.single [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.Slice.parallel [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.Slice.link [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.Slice.perm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.reserved [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.against [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.pairwise [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.Slice.valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.visit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.validation [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.check [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.Spec.middle_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.Spec.empty_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.Spec.extras_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Specs.nativePartition [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Specs.compilerPartition [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Stream.commitments [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Stream.recorded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Stream.number [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Stream.first [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Stream.seek [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Frame.lookup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Frame.lookup_row [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Stream.nontrivial [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Stream.noCollisions [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Stream.third [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Frame.queries [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Matches.array [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Stream.retrieved [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Stream.second [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.numbered [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Frame.sigma [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.native_order [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Specs.stream [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Frame.trash [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.copy_aligned [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.payload_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Frame.rejected [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Specs.size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Stream.updates [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Frame.z_agrees [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Frame.z_last [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Indexed.mono [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.needed_positive [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.linear_small [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.sizing [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Schedule.total [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Schedule.relative [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Schedule.absolute [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Schedule.Can.fixed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Schedule.Can.next [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Schedule.Can.map [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Schedule.position [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Schedule.origins [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Schedule.align [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Schedule.nodes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Schedule.index_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Schedule.underlying [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Schedule.gate_total [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Schedule.visit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Access.next_done [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Access.Finishes.bind [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Access.External.push [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Access.Exec.block [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Access.Exec.init [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Access.Exec.assign [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Access.Exec.effect [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Access.Exec.cond [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Access.Exec.switch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Access.Exec.cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Budget.file [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.Chunk.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.Chunk.checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.declared_after [propext] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.prototypes_append [propext] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Access.Atom.lit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Access.Atom.var [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Access.Args.exact [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Access.Eval.call [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Access.Eval.builtin [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Access.Atom.builtin [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.helpers [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.permanent [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.validator [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.lift_line [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Access.Iter.done [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Access.Iter.step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Access.Iter.walk [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Access.Exec.loop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Access.Atom.load [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Access.Eval.store [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Access.Eval.copy [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Access.Eval.staticcall [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Access.External.failure [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Access.External.inverse [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Access.pcs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.pcs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.lift_seq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.nested [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.clean [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.cut [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.use [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.scan_cons [propext] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.bound_scan [propext] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.reduce_expr [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.afterAll_shape [propext] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.proto_shape [propext] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.labels_shape [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.smoke_zero [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.smoke_shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.smoke [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.first_check [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Access.Finishes.inv [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Access.append [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Access.Runs.append [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Access.Runs.cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Access.Runs.cost [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.Supply.of_scope [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.no_cptr [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.supplies [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.public_names [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.artifact [propext] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.switches [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.line_shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.region_shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.region_of_shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.seq_of_shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Access.keys_setMany [] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Access.keys_restore [propext] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Access.join_keys [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Access.on_true [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Access.block [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Artifact.challenge_at [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Artifact.Ready.challenge [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Artifact.Ready.order [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Artifact.Ready.total [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Artifact.Ready.selector [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Artifact.Ready.wrapper [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Artifact.Ready.locations [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Artifact.digest [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Artifact.phases [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Artifact.mul_max [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Artifact.smoke_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Artifact.smoke_pos [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Artifact.smoke_gas [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Artifact.Ready.smoke [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Artifact.gas_rhs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.origin [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.Executed.assembly [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.state_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.stack_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.keys [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.Executed.sources [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.Executed.blocks [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.both [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.proceed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.compact [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.compress_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.compressTheta_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.pointer_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.Produces.bind [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.Produces.pure [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.Produces.observe [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.Produces.lift [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.Produces.run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.Produces.line [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.Produces.lines [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.Produces.push [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.Produces.conditional [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.Produces.map [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.Produces.fold [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.Produces.result [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.fusion_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.evaluate_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.evaluateReset_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.max_parallel [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.shared_rows [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.lookup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Artifact.Ready.render [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Artifact.materialize [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.newRel [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.Executed.addressed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.Produces.patch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.Produces.update [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.permutation [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.reserve [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.sized [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.offsets [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.data_adjust [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.Concrete.adjust [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.StackRoom.adjust [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.data_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.physical [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.room [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Artifact.contains [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Artifact.Ready.external [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.columns [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.after [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.lowered_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.run_plan [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.read_step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.lift_step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.widths_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.maximum_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.parallel [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.perm_words [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.scratch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Artifact.fixed_empty [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Artifact.base [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Artifact.wide [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Artifact.Settings.terms [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Artifact.Settings.bases [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.shared_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.get_sigma [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.sources [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.idx [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.indexed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.trash_terms [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.lookup_terms [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.Produces.empty [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Callback.trash [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Arithmetic.actual [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Arithmetic.of_counts [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Manifest.from_typed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Manifest.ready_typed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Selector.typed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Budget.append [propext] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Budget.block [propext] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Budget.length [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.relative_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.relativeCheck_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.alternative_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.fallback_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.selected_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Callback.qvm_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.vm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.layout [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.Spec.order [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.Spec.register_moved [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.Spec.join [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Arena.Spec.valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsText.loop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.native_buckets [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsCode.generated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsCode.trace_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsCode.total [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsCode.set_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsCode.materialize_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsCode.trace_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.matrix_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsText.suffix_name [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsText.suffix_atom [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsText.inj [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsText.basis [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsText.term [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsText.evalAt [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsText.single_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsText.horner_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsText.interpolation [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsText.evaluations [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsText.products_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsText.inverse_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsText.pair [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsText.powers [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsText.Readable.word [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsText.rolled [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsText.set_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsText.stage [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsText.folded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsText.staged [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsText.walk [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Reindex.build [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Specs.prepared [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.sort_matches [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Specs.rotation [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Reindex.maximum [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Specs.small [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.rotations_nd [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsText.Span.line [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsText.note [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsText.mapped [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Specs.valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.max_rotation [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.min_rotation [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.negative [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.header_map [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.agrees [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.environment [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.accepts [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.Realized.published [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.Realized.native [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.Realized.common [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.Realized.fits [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.common [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.Common.check [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.base [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.pinned [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.suffix [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.widened [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.acc_shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.dump_initial [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.dump_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.dump_words [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.dump_coord [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.coord_at [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.two_id [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.two [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.header_word [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.get_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.header_read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.leading [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.g1_header [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.g2s [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.roundtrip [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.encode_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.pack [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.reverse48 [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.halves [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.point [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.slots [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.Reserve.syntax_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.proof_shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.call_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.call_limit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.transport [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Payload.map_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.forget_labels [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.forget_helpers [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.absorbed_points [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Sizes.total [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Available.kept [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Available.present [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Available.ordinary [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.coverage [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.columns [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.checks [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.emitted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Render.step_cursor [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Render.group_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Render.group_cursor [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Render.count_filter [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Render.groups_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Render.materialize_cursor [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Render.whole_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Render.total [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.along [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.comm_entry [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.comm_update [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.comm_impl [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.comm_sort [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.comm_sets [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Render.traceGroup_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Render.traceBlock_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Render.final_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Render.limb_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Render.selected_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Render.step_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Render.group_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Render.materialize_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.at_chunk [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.from_chunk [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.adv_ref [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.allocated_sizes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Sizes.reach [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Render.insert_mem [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Render.tree_mem [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Render.rotations_mem [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Render.indexOf [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Render.enum [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Render.mapped [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Render.folded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Render.rot_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Render.inner_mem [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Render.row_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Render.interpolate_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Render.traceWalk_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Render.first_safe [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Render.power_positive [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.Render.evaluateAt_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.input_list [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.covered [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Pcs.validates [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.placement [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.pcs_output [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.fresh_funcs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.bridge_start [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.guard [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.init [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.exit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.check_line [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.guards [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.plain_region [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.reject_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.guard_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.guards_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.hash [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.display_zero [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.display_pad [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.indent [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Load.runs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Load.step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Load.emitted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Load.to_plan [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Load.values [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.bridge_loading [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.load_shape [propext] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.load_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.load_decls [propext] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.tree_no_q [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.write_no_q [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.no_marker [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.no_helpers [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.Outer.checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.Outer.joined [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.Outer.shell [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.Outer.base [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.preamble_decls [propext] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.preamble_sig [propext] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.preamble_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.bridge_main [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.typed_main [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.Trail.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.case_row [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.branches [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.fallback [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.Form.switch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.tuple [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.args [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.invocation [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.from_read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.Forms.doc [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.records [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.resolved [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.Doc.cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.Doc.braces [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.Form.block [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.assignment [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.Form.init [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.Form.cond [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.Form.loop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.Form.function [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.Full.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.Full.prefix [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.Pending.close [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.word [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.literal_word [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.Context.bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.Context.spelling [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.Context.bridge [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.roundtrip [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.Roundtrip.block [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.Roundtrip.indent [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.typed_num [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.typed_two [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.typed_field [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.tree [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.store [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.jinja [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.lines [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.indented [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.writes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.direct_writes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.indent_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Print.wrap [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.print_tree [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.tree_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.print_store [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.typed_store [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.typed_writes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.writes_prototypes [propext] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.writes_after [propext] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.writes_region [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Formal.scalar_zero [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Formal.scalar_one [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Formal.scalar_add [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Formal.scalar_neg [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Formal.scalar_mul [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Formal.form_plus [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Formal.form_times [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Formal.cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Formal.perm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Formal.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Formal.scale [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Formal.multiply [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Formal.expansion [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.Executed.callback [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.address_map [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.reader [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Reader.slot [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Reader.sets [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Reader.lookups [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Reader.trash [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Reader.sigma [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Reader.advice [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Reader.inst [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Reader.fixed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.stack_emit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.peak_packet [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.max_program [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.length_ops [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.stack_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.Materialized.check [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.Materialized.checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Tracked.chain [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Tracked.pure [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Reader.Produced.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Reader.Produced.one [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Reader.Produced.push [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Reader.active [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Reader.helper_term [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Reader.helper_one [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Reader.helper_all [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Reader.query [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Reader.eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Reader.expression [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Reader.compress_fold [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Reader.compressed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.Executed.ready [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.Executed.generate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.Produced.core_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Artifact.Ready.evaluator [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Artifact.as_nat [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Artifact.as_calldata [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Artifact.Built.validate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Artifact.Ready.model [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.vk_align [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.theta_align [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.storage [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Storage.top [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Storage.batch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Storage.dest [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Storage.main [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Storage.inputs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Storage.safe [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Good.mono [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Good.shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Good.lit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Good.neg [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Good.plus [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Good.times [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Good.minus [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Gives.ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Gives.step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Gives.bind [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Gives.post [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Gives.list [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Gives.array [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Gives.index [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Reader.groups [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Reader.denominators_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Reader.product_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Reader.derivative_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Reader.extraction [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Reader.guarded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Reader.guarded_list [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Reader.sizes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Reader.lookup_all [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.overall [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.base_all [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.wide_all [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.addresses [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.separate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.reserved [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.low [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.edge [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.stack_hi [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.align [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.scratch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.prepare_all [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.physical_parts [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.plan_all [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Reader.column [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Reader.product_term [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Suitable.guards_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Suitable.replies [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.no_marker [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.no_call [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.helpers [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.related [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Ready.resolvable [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.resolvable_absolute [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Resolvable.parse [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Resolvable.gates [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.Executed.storage [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.Executed.suitable [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.Executed.replies [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Suitable.terms [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Suitable.coverage [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Suitable.length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.suitable [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Reader.boundaries [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Reader.middle [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Reader.permutation [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Gives.fold [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Gives.loop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Reader.trash_one [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Reader.trash_all [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.positive [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Reads.of_covered [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Shape.mono [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Fits.mono [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Valid.mono [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.horner [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.lines [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Schedule.align_from [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Schedule.total_of_resolvable [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Schedule.physical [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsText.scalar [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsText.msmPair [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsText.selectorScalar [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Relative.before [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Relative.compute [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Relative.generated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Relative.generated_wide [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Relative.realized [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Relative.checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Relative.frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Relative.plan [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Relative.plan_base [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Relative.plan_wide [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.point_shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.point_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.point_roundtrip [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.point_lines [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Formal.rank_inj [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Formal.key_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Formal.cons_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Formal.factors_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Formal.Canon.equal [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Formal.canonical [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Formal.normal_order [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Formal.sorted_order [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Formal.total_order [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Callback.expressions_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Callback.family_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Callback.weighted_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Ending.expr_lit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Ending.batch_inlined [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Ending.batch_check [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Ending.helpers_inline [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Ending.validate_inline [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Ending.guard_inline [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Ending.gas_amount [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Ending.guard_check [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Ending.last [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Ending.scratch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Ending.stages [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Ending.pinned [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Ending.single [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Ending.batch_terms [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Ending.low [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Ending.room [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Ending.fixed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Ending.final_fit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Ending.batch_fit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Ending.acc_fit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Ending.protected_events [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Ending.protected_point [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Ending.safe_parser [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Ending.safe_middle [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsText.final [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsText.materialize [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsText.expansion [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsText.x4_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsText.vLines_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsText.Ready.printed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsText.Ready.gives [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.allocatedDomain [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Specs.originates [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Specs.readablePoints [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Frame.reads [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Specs.wordReadable [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Specs.ready [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Specs.pcsPrinted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsTyping.Fits.fresh_id [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsTyping.Fits.bind [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.LiteralDirect.Certificate.whole [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.LiteralDirect.Certificate.family [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.LiteralDirect.terms_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.LiteralDirect.Certificate.printed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.LiteralDirect.Certificate.parse [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.LiteralDirect.Certificate.typed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.Surface.joined [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.start_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.surface [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.mem_insert [propext] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.mem_sort [propext] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.mem_push [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.mem_fold [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.used [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.allowed_code [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.used_ops [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.inactive [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.disabled [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Shifted.of_piece [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Span.take [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Span.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Span.finish [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Shifted.span [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Span.blank [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Span.conditional [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.At.rewrite [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.At.get [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.At.put [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.At.frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.At.expr [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.At.atExpr [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Computes.store [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Computes.put [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Inputs.frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.prime [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Inputs.eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Inputs.compute [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Eval.test [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Exec.declaration [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Exec.scope [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Exec.same [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Exec.skip [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Exec.branch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Exec.casesOf [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Exec.endLoop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Exec.iterate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Exec.loop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Eval.mono [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Eval.literal [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Eval.at_local [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Eval.first [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Eval.second [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Eval.third [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Eval.load [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Eval.cell [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Eval.addmod [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Eval.mulmod [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Eval.concrete [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Eval.iszero [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Printed.expression [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Printed.gates [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Printed.initial [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Printed.certificate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Image.free_live [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Image.distinct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Image.supported [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Image.parsed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Image.base [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Image.selectors [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Image.lower [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Image.powers [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Image.bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Image.free [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Image.challenge_free [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Image.result_free [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Image.input_free [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Image.const_below [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Image.const_free [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Image.resolve [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Image.agree [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Image.check [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Image.printed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Represents.field [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Represents.lit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Represents.scalarValue [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Represents.zero [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Represents.one [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Represents.add [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Represents.mul [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Represents.minus [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Computes.mono [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Computes.rewrite [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Computes.lit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Computes.cell [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Computes.plus [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Computes.times [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Computes.neg [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Formal.total_push [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Formal.total_fold [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Formal.total_collect [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Formal.after_push [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Formal.strictly [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Formal.unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Formal.fresh [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Formal.vanish [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Formal.complete [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Exec.mono [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Exec.nil [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Exec.cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Exec.single [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Exec.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Exec.letVal [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Exec.letZero [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Exec.assign [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Exec.store [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Exec.mstore [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Exec.pop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Printed.inside [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Printed.bucket [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Printed.main [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Printed.power [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Printed.prime [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Printed.step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Printed.powers [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Printed.init [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Printed.add [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Printed.middle [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Writes.Printed.last [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Backend.Lex.fastRead [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.structured_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Ceremony.Input.retry_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Abstraction.next [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Abstraction.local_bind [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Abstraction.assign [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Abstraction.effect [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Abstraction.discard [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Abstraction.scope [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Abstraction.branch_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Abstraction.dispatch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Abstraction.begin_loop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Abstraction.repeat_loop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Abstraction.args [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Abstraction.expr [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Abstraction.test [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Abstraction.get [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Abstraction.put [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Abstraction.restore [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Abstraction.unknown [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Abstraction.miss [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Abstraction.hit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Abstraction.Ready.extend [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Abstraction.Ready.full [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Abstraction.call [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Abstraction.step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Abstraction.advance [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Abstraction.execute_rule [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Abstraction.replay [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Abstraction.read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Abstraction.concrete [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Abstraction.one [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Abstraction.two [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Abstraction.three [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Abstraction.supply [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.Assembler.distinct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Assembly.planned [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Assembly.sorted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Assembly.simple [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Assembly.addresses [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Assembly.published [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Assembly.stages [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Relative.Routed.assembly [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.External.parameters [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.External.surface [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.External.frame_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.External.ready [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.External.view [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.External.same_word [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.External.fixed_read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.External.names [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.External.inline_call [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.External.caller_checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.External.same_model [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.External.same_core [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.External.same_math [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.External.same_check [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.External.is_external [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.External.addresses [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.External.pin_matches [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.External.linked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.External.bounds [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.External.low_return [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.External.ports [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.External.placed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.External.inputs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.External.writes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.External.progress [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.External.body [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.External.pointer [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.External.includes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.External.fields [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.External.region [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.External.pin_independent [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.External.companion [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.External.choose [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.External.literal [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.External.select [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.External.validate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.External.evaluate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsCode.block3_eq [propext] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsCode.shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Read.mask [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Read.sub [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Steps.pcs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Steps.run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Steps.invoke [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.invoke_access [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Steps.copy [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Iter.step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Read.lt [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Read.address [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Read.position [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Aligned.set [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Aligned.get [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Steps.walk [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Read.binary [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Read.ternary [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Read.local' [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Seq.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Exec.cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Holds.pop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Tracks.store [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Exec.init [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Exec.assign [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Exec.inverse [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Steps.stage [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsTyping.basis [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsTyping.prefixProducts [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsTyping.xPowers [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsTyping.stage [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsTyping.straight [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsTyping.expansion [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsTyping.word [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsTyping.invert [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsTyping.op61 [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsTyping.final [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsTyping.step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsTyping.materialize [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsTyping.horner [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsTyping.interpolation [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsTyping.inverseAt [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsTyping.limb [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsTyping.checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsTyping.powers [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsTyping.evaluations [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsTyping.differences [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsTyping.Step.loop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsTyping.Step.put [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsTyping.Step.main [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsTyping.Step.enumerate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsTyping.Step.reverse [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsTyping.term [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsTyping.vLines [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsTyping.walk [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsProof.Specs.pcsScope [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Assembly.expected_compact [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Published.compact_readable [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Published.compact [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.Reserved.expr [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.Kept.free [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.Kept.enter [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.Kept.after [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.map_line [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.raw_expr [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.raw_nil [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.raw_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.raw_cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.map_seq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.map_scan [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.local_bridge [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.raw_scan [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.mapRaw_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.raw_seq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.mapSeq_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.emit_entry [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.cases_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.pushConst_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.pushMemLiteral_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.add_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.mul_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.neg_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.main_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.selector_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.response_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.good_basic [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.good_native [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.good_folds [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.good_dispatch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.loop_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.callbackText [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.permutation_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.lookup_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.trash_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.Checked.optional [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.Checked.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.Checked.switch_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.basic_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.arms_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.branch_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.selectorTails [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.after_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.tail_heading [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.tail_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.result_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.suffix_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.names_common [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.names_ctx [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.raw_names [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.raw_supply [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.parsed_body [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.below_max [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.good_all [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.tests_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.finish_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.update_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.tails_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.tails_shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.suffix_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.suffix_prototypes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.pushMemToken_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.pushMemTokenOffset_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.typed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.block [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.parsed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.helpers_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.program_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.program_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.program_sig [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.program_decl [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.init_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.registers_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.clear_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.tabulate_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.setup_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.setup_after [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.setup_prototypes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.prologue_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.prologue_after [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.prologue_prototypes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.loop_tokens [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.printed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.checkedAddresses [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.selected_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.selectPost_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.memory_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.pushMemToken_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.pushMemTokenOffset_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.empty_inline [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.prologue [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.setup_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.registers_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.legend [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.before_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.prefix_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.token_arm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.token_false [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.token_true [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.pushConst_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.pushMemLiteral_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.add_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.mul_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.neg_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.foldMain_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Qvm.foldSelector_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Span.lines [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Span.writes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Shifted.prefix16 [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Shifted.prefix24 [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.be_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.be_lt [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.be_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.window_word [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.slice_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.slice_digits [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.upper [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Fetched.full [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Fetched.left [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Fetched.right [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Fetched.first [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Fetched.rest [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Contents.segment [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Contents.decode [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Contents.constant [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Path.of_image [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Path.power_aligned [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Path.power_mem [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Path.query [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Path.initial [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Path.push [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Path.current_at [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Path.weighted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Path.stores [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Path.run_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.nat_word [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.word_nat [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.add [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.sub [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.scale [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.shift [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.mask [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.ult [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.word_inj [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.word_ne [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.compare [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.zero [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Contents.high [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.Produced.pieces [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.Produced.compact [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.Produced.inline [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Region.guard [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Region.word [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Region.code_in [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Region.const_out [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Region.ops [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Region.args [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.add_coeff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Room.empty [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Room.push [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Room.more [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Room.past [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Room.preserve [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Access.active [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Access.challenge [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Access.fetch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Access.constantAt [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.lookup_in [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.no_input [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.window_in [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.window_out [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.fixed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.actual [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.prime_address [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.lit_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.add_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.mul_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.neg_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.main_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.bucket_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.callback_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.dispatched [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Eval.cast [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Eval.imm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Eval.var [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Eval.loadNat [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Eval.arith [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Eval.addNat [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Eval.subtract [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Eval.wordOffset [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Eval.less [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Eval.greaterOff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Eval.lessOff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Eval.eqOn [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Eval.eqOff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Eval.nonzero [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Eval.sameXor [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Exec.unit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Exec.iter [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Exec.restore_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.selectPushConst [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.selectPushMemToken [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.selectPushMemTokenOffset [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.selectAdd [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.selectMul [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.selectNeg [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.selectFoldMain [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.selectFoldSelector [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.selectNativePermutation [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.selectNativeLookup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.tail_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.tail_names [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.result_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.suffix_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.inner_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.substituted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.actual_body [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.quiet_set [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.quiet_ends [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.quiet_staged [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Constants.of_expected [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Constants.prime [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Constants.local [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.be_one [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.be_two [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.be_four [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.be_selector [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.be_token [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Contents.opcode [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Contents.index [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Contents.selector [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.bucket_index [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.bucket_gap [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Contents.offset32 [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.prepare_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.fill_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.fill_no_let [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.prologue [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.prologue_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.prologue_names [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.loop_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.at_add [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.Executed.addresses [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.tail_bounds [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.found_optional [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.joinFound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.found_all [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.close_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.close_cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.close_switch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.find_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.find_optional [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.found_close [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Exec.switch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.chosen [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.choose_public [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.choose_theta [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.token_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.offset_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.public_switch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.theta_switch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.filtered [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.project [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.shadow_out [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.retained [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.shadow_const [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.replay [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.closedWrite [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.no_bind [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.no_shadow [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.lookup_map [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.lookup_input [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.At.initial [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.Executed.bounds [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.certificate_of [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Check.Materialized.certificate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Prepared.span [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Prepared.window [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Qvm.Emit.Prepared.coefficient [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.External.source [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.External.compiled [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Raw.invoke [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Raw.walk [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Raw.enumerate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Raw.map [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Evaluations.Cell.read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Evaluations.Assets.frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Evaluations.Rolled.apply_row [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Evaluations.complete [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Evaluations.mix_step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Evaluations.Rolled.walk [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Evaluations.full [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Evaluations.successor [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Evaluations.offset_small [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Evaluations.rolled_bound [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Evaluations.init [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Evaluations.Rolled.done [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Evaluations.save [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Evaluations.prepare [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Evaluations.cur_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Evaluations.straight [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Evaluations.Index.unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Evaluations.Prepared.next [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.fields_push [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.mixed_set [propext] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Writes.load [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.cell_keep [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Raw.writeAt [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.literals [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.mask_key [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Still.insert [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.names_get [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.names_set [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Powers.walk [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Powers.complete [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Powers.history_at [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Raw.copy [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Raw.assign [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Raw.pcs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Reaches.drop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Reaches.reverse [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Series.run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Series.permissions [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Walkers.advance_neg [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Walkers.up [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Walkers.down [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Walkers.complete [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Walkers.origin [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Flow.PcsSim.Walkers.start [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Legacy.resume [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Legacy.active [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Legacy.LayoutInfo.origin [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Legacy.LayoutInfo.reserve [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Legacy.LayoutInfo.real [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Legacy.LayoutInfo.sorted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Legacy.assembly [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Legacy.header [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Legacy.key [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Legacy.counts [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Legacy.size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Legacy.from_key [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Legacy.erase [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Legacy.attached [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Legacy.unchanged [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Legacy.render [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Legacy.generated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Legacy.reprobe [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Legacy.lower [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Legacy.recover [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Legacy.plan [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Legacy.original [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Legacy.record [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Legacy.sample [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Legacy.Sample.independent [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Legacy.frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Legacy.limits [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Rotation.base_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Rotation.widened_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Rotation.sufficient [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Rotation.space [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Rotation.opening [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Rotation.wide [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Rotation.resize [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Rotation.maximal [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Rotation.poseidon [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Rotation.poseidon_base [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Rotation.poseidon_public [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Rotation.largest [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Rotation.excluded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Rotation.nonempty [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Rotation.refuses_none [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Rotation.current [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Rotation.next [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Rotation.last [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Rotation.of_perm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Rotation.of_lookup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Rotation.of_opening [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Rotation.image [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Rotation.geometry_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Rotation.all_zero [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Rotation.repeated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Rotation.collision [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Rotation.boundary [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Rotation.of_single_perm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Rotation.of_single_lookup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Rotation.of_single_advice [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Rotation.repeat_slot [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Rotation.sites [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Rotation.check [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Rotation.unit_order [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Rotation.iff_mod [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Rotation.distinct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.Bridge.local_vars [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.Agree.term [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.Agree.map [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.Agree.map_line [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.Agree.map_seq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.Agree.consistent [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.Agree.inline_seq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Quotient.Arm.full [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Quotient.Arm.vm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Quotient.Arm.direct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Quotient.Arm.optimized [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Quotient.Arm.pinned [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Quotient.pinned_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Quotient.external_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.caller_supply [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.caller_typed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.caller_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Eval.intro_typing [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Eval.finish_typing [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Eval.readable [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Eval.check [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Eval.load_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Eval.guard_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Eval.guards_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Eval.bind_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Eval.start_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Eval.close [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Eval.layout [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Eval.map_labels [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Eval.titles [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Eval.Layout.scope [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Eval.Layout.supply [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Eval.cut_banner [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Eval.cut_intro [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Eval.first [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Eval.entry_point [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Eval.conclusion [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Eval.pack_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Eval.end_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Eval.notes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Eval.body_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Eval.reader [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Eval.unambiguous [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Eval.compare_source [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Eval.columns [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Eval.rows_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Eval.Layout.clean [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Eval.distinct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Eval.spelled [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Eval.text_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Eval.cut [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.Kept.afterAll [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.Reserved.cases [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.Reserved.assign [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.Reserved.line [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.Reserved.seq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.Reserved.excludes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.mapRaw_empty [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.identity_inline [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.identity_raw [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.OptimizedScope.printed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.OptimizedScope.closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.OptimizedScope.chunk [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Patch.Swap.compose [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Patch.Swap.hit [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Patch.Swap.clear [propext, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Patch.Swap.segment [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Patch.surface [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Patch.Form.chain [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Patch.ready [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Patch.repaired [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Patch.window [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Patch.repairFor [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Patch.Chain.compose [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Patch.Chain.apply [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Patch.Chain.closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Patch.Chain.far [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Patch.Far.hex [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Quotient.split_at [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Quotient.linear_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.qvm_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.linear_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.bridge_seen [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.Typing.transcript_sig [propext] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Board.fixedWords [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Board.stateBound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Board.main [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Board.bucketBefore [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Board.powerBefore [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Board.stackBefore [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Board.selector [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Board.power [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Board.stack [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Board.allowMain [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Board.allowBucket [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Board.allowPower [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Board.allowStack [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Board.endPC [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Board.chipAt [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Board.safe [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.store_one [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.store_all [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.boundary_off [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.store_action [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.permutation_walk [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.lookup_walk [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.quiet.qconst [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.load_cell [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.push_constant [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Core.frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Core.putMain [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Core.putSelector [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Core.mainAt [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Core.bucketAt [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Core.powerAtExpr [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Core.writeMain [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Core.writeSelector [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.op_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Route.no_columns [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Script.walk [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Script.drive [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.stack_positive [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.at_head [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Tape.operand [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Tape.expression [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Families.markers [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.permuted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.looked_up [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.callback_walk [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.native_split [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.native_total [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.program_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.gates_walk [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.peak_lower [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.width_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.width_one [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.digits [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Here.left [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Here.right [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Here.single [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Here.body [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Here.enabled [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Here.token [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.quiet_op [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Walking.nil [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Walking.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Walking.each [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Walking.action [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Walking.done [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.quiet.withEval [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.boundary_single [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.advance_main [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.main_action [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.main_walk [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.push_offset [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.fold_walk [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.packet_walk [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.quiet.more [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.quiet.ptrEnv [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.read_pointer [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.read_byte [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.push_public [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.quiet.combine [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.reduce_two [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.negate_top [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.quiet.fresh [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.quiet.get [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.quiet.set [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.quiet.hasTop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.quiet.topVal [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.quiet.sp [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.quiet.pc [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.quiet.endPC [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.quiet.consts [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.quiet.program [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.quiet.challenge [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.quiet.mod [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.quiet.set_hasTop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.quiet.set_topVal [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.quiet.set_sp [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.quiet.set_pc [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.state_scope [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Script.route [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Script.items [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Script.code [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Script.pool [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Script.limit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Script.labels [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Script.expressions [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Script.extra_none [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Script.no_gaps [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Script.start [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.quiet.select [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.read_selector [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.quiet.acc [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.selector_ptr [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.power_ptr [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.scale_gap [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.select_store [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.selector_action [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.selector_walk [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.save_spill [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.push_spill [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.assign_new [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.advance_pc [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Tape.bind [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Tape.push [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Tape.keep [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Tape.constant [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Tape.publicInput [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Tape.theta [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Tape.neg [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Tape.add [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Tape.mul [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.total_one [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.total_main [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Tracks.start [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Tracks.main [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Tracks.selector [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Tracks.many [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Tracks.finish [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Written.read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Written.push [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Written.frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Written.rewrite [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Preserves.refl [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Preserves.trans [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Preserves.written [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Preserves.push [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Backed.frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.Backed.spill [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.at_nil [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.at_cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.slot_add [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.pc_add [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Interpret.word_add [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.unbumped_pos [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Seeded.orthogonal [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Seeded.at_power [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Seeded.sum [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Seeded.geometric [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Seeded.off_domain [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Seeded.length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Seeded.group_sum [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Seeded.group_power [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Seeded.total [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Seeded.power [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Seeded.linear [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Seeded.grid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Seeded.Grid.nonzero [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Seeded.setup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Seeded.all_powers [propext, Classical.choice, Quot.sound] native []
#assert_axioms Midfall.CheckedGenerator.Coverage.Seeded.downsize [propext, Classical.choice, Quot.sound] native []
