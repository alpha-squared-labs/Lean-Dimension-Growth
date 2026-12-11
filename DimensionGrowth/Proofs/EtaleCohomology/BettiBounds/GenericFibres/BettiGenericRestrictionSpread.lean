/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGenericRestrictionFlags
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.ZeroStalkAtGenericPoint
public import StacksFrontier.CategoryTheory.Sites.LocallyBijectiveUniverse

/-! Simultaneous specialization of finitely many constructible obstructions
on the affine parameter space of flags. The sheaves need only vanish at one
geometric generic point. The resulting flag is defined over a finite
extension and has invertible pivot matrices at every stage. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
namespace DimensionGrowth.BettiPhaseGraph.GenericFlag

variable {r : ℕ} {Ω : Type} [Field Ω] [Infinite Ω]
variable (k : Type) [Field k] [Algebra k Ω] [Algebra.IsAlgebraic k Ω]

local notation "P" => MvPolynomial (Index r) Ω
local notation "T" => PrimeSpectrum P

/-- All the constructible bad loci that miss the generic point can be avoided
by the same flag, together with every singular leading-minor locus. -/
theorem exists_regular_flag_avoiding {I : Type*} [Finite I] (bad : I → Set T)
    (hc : ∀ i, IsConstructible (bad i)) (η : T) (hη : η ∈ genericPoints T)
    (hbad : ∀ i, η ∉ bad i) :
    ∃ L : IntermediateField k Ω, FiniteDimensional k L ∧ ∃ x : Index r → L,
      (∀ i, parameterPoint (fun a ↦ (x a : Ω)) ∉ bad i) ∧ ∀ t, (pivot x t).det ≠ 0 := by
  classical
  let C := ⋃ i, closure (bad i)
  let W : TopologicalSpace.Opens T :=
    ⟨Cᶜ, (isClosed_iUnion_of_finite fun i ↦ isClosed_closure (s := bad i)).isOpen_compl⟩
  have hηW : η ∈ W := by
    change η ∉ ⋃ i, closure (bad i)
    simpa only [Set.mem_iUnion, not_exists] using
      fun i ↦ notMem_closure_of_mem_genericPoints_of_isConstructible hη (hc i) (hbad i)
  obtain ⟨L,hL,x,hx,reg⟩ := exists_regular_flag_in_open k W ⟨η,hηW⟩
  exact ⟨L,hL,x,fun i hin ↦ hx (Set.mem_iUnion_of_mem i (subset_closure hin)),reg⟩

local notation "S" => Spec (CommRingCat.of P)
variable (B : BigEtaleSite.{0})

local instance : ∀ (Z : B.Scheme) (V : SmallEtale B Z.obj Z.property),
    HasWeakSheafify ((SmallEtale.topology B Z.obj Z.property).over V) AddCommGrpCat.{1} :=
  SmallEtale.hasWeakSheafify_over_addCommGrpCat.{0,0} B

local instance : ∀ (Z W : B.Scheme) (f : W ⟶ Z),
    ((smallEtaleBaseChange B f).sheafPushforwardContinuous AddCommGrpCat.{1}
      (SmallEtale.topology B Z.obj Z.property) (SmallEtale.topology B W.obj W.property)).IsRightAdjoint :=
  SmallEtale.isRightAdjoint_smallEtalePushforward_addCommGrpCat.{0,0} B

/-- For finitely many constructible abelian sheaves on the flag parameter
space, vanishing at a chosen geometric generic point implies vanishing at
every geometric point over a single flag defined over a finite extension. -/
theorem exists_regular_flag_with_zero_stalks (hS : B.Contains S) {I : Type*} [Finite I]
    (F : I → Sheaf (SmallEtale.topology B S hS) AddCommGrpCat.{1})
    (hF : ∀ i, IsConstructibleAbelianSheaf B (B.obj S hS) (F i))
    (η : T) (hη : η ∈ genericPoints T) (p : GeometricPoint S) (hp : p.LiesOver η)
    (hv : ∀ i, IsZero (etaleStalk B S hS p (F i).obj)) :
    ∃ L : IntermediateField k Ω, FiniteDimensional k L ∧ ∃ x : Index r → L,
      (∀ i (s : GeometricPoint S), s.LiesOver (parameterPoint (fun a ↦ (x a : Ω))) →
        IsZero (etaleStalk B S hS s (F i).obj)) ∧ ∀ t, (pivot x t).det ≠ 0 := by
  classical
  let : ∀ (Z : B.Scheme) (V : SmallEtale B Z.obj Z.property),
      ((SmallEtale.topology B Z.obj Z.property).over V).WEqualsLocallyBijective
        AddCommGrpCat.{1} := fun _ _ ↦ wEqualsLocallyBijective_addCommGrpCat_of_essentiallySmall.{1,1,0} _
  let bad : I → Set T := fun i ↦ supportSheaf B S hS (F i)
  have hc : ∀ i, IsConstructible (bad i) := fun i ↦ isConstructible_supportSheaf B (B.obj S hS) (F i) (hF i)
  have atPoint (i : I) (s : GeometricPoint S) (x : T) (h : s.LiesOver x) :
      x ∉ bad i ↔ IsZero (etaleStalk B S hS s (F i).obj) :=
    ((mem_supportSheaf_iff B S hS (F i) s x h).not.trans not_not).trans
      (isZero_etaleStalk_ulift_iff B S hS (F i) s)
  obtain ⟨L,hL,x,hx,reg⟩ :=
    exists_regular_flag_avoiding k bad hc η hη (fun i ↦ (atPoint i p η hp).2 (hv i))
  exact ⟨L,hL,x,fun i s h ↦ (atPoint i s _ h).1 (hx i),reg⟩

end DimensionGrowth.BettiPhaseGraph.GenericFlag
