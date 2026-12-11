/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Families.FourierCurveGenericLine
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierSteinPencil
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Cohomology.FourierPencilTopDirectImage

/-! Induction on the dimension of a proper irreducible scheme through its Stein
pencil. Only high direct images at closed points are needed in the induction. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth
open EtaleCompactSections EtaleBaseChange
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
local notation "M" => ModuleCat.{0} (ZMod 2)
local notation "N" => ModuleCat.of (ZMod 2) (ZMod 2)
local notation:max "L" X:arg => (constantSheaf (Scheme.smallEtaleTopology X) M).obj (N)

/-- Relative vanishing for the constant binary sheaf at the closed points
of the normal Stein pencils occurring in dimension e+1. -/
@[expose] def FourierSteinClosedVanishing (K : Type) [Field K] (e : ℕ) : Prop :=
  ∀ (Y C : Scheme.{0}) [IsIntegral Y] [IsNormal Y] [IsIntegral C] [IsNormal C]
    (v : C ⟶ projectiveLine K) [IsFinite v] [IsDominant v] (f : Y ⟶ C)
    [IsProper f] [IsDominant f] [GeometricallyConnected f],
    topologicalKrullDim C = 1 → topologicalKrullDim Y = (e+1 : ℕ) →
    (∀ {Ω : Type} [Field Ω] (s : Spec (.of Ω) ⟶ C), topologicalKrullDim (pullback f s : Scheme.{0}) ≤ e) →
    ∀ x : C, IsClosed ({x} : Set C) → ∀ q, 2*e < q →
      IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj (((push f (ZMod 2)).rightDerived q).obj (L Y)))

section Pencil
variable {K : Type} [Field K] [IsAlgClosed K] [NeZero (2 : K)]
variable {X C : Scheme.{0}} [IsIntegral C]
local notation "η" => genericPoint C
local notation "Ω" => AlgebraicClosure (SeparableClosure (C.residueField (η)))
local notation "s" => geometricPoint (η)
local notation "t" => Spec.algebraMap (SeparableClosure (C.residueField (η))) (Ω) ≫ (s)

/-- A binary top class on the geometric generic fibre gives a binary top
class on the total space once the high closed stalks vanish. -/
theorem fourierPencilTop_of_closedStalks (c : C ⟶ Spec (.of K)) [IsProper c] (f : X ⟶ C) [IsProper f]
    (e : ℕ) (dimC : topologicalKrullDim C = 1) (dim : topologicalKrullDim (pullback f (t) : Scheme.{0}) ≤ e)
    (closed : ∀ x : C, IsClosed ({x} : Set C) → ∀ q, 2*e < q →
      IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj (((push f (ZMod 2)).rightDerived q).obj (L X))))
    (top : Nonempty (fourierOrdinaryConstantBinary (pullback f (t)) (2*e) ≃+ ZMod 2)) :
    Nonempty (fourierOrdinaryConstantBinary X (2*(e+1)) ≃+ ZMod 2) := by
  let F := L X
  have rel (q : ℕ) (hq : 2*e < q) : IsZero (((push f (ZMod 2)).rightDerived q).obj F) := by
    apply EtaleLinearHom.geometricStalks_conservative.isZero_iff.mpr
    intro x
    by_cases eq : x = η
    · subst x
      exact fourierGenericPencilHigher c f e dim 1 q hq F (by
        simpa only [pow_one] using coefficientAnnihilator_of_ring F (ZMod.natCast_self 2))
    · exact closed x (curve_closedPoint_of_ne_generic dimC.le eq) q hq
  let H := sheafCompose (pullback f (t)).smallEtaleTopology (forget₂ M AddCommGrpCat.{0}) ⋙
    Sheaf.functorH.{0} (pullback f (t)).smallEtaleTopology (2*e)
  let s0 := (fourierGenericPencilStalk f F (2*e)).trans
    ((H.mapIso (arithmeticPullbackConstant M (pullback.fst f (t)) (N))).addCommGroupIsoToAddEquiv.trans top.some)
  obtain ⟨base⟩ := fourierCurveH2OfGenericLine c dimC _ (fourierBinaryModuleIsoOfAddEquiv s0)
  rw [show 2*(e+1) = 2+2*e by omega]
  exact ⟨(fourierPencilTopDirectImage c dimC.le f F (2*e) rel).trans base⟩
end Pencil

/-- Induction across algebraically closed extensions of the same characteristic.
The geometric generic fibres may be nonreduced. -/
theorem fourierIrreducibleTop_of_steinClosed (p₀ : ℕ)
    (closed : ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p₀] [NeZero (2 : K)],
      ∀ e, FourierSteinClosedVanishing K (e+1)) (n : ℕ) :
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p₀] [NeZero (2 : K)]
      (X : Scheme.{0}) [IrreducibleSpace X] (p : X ⟶ Spec (.of K)) [IsProper p],
      topologicalKrullDim X = (n+1 : ℕ) → Nonempty (fourierOrdinaryConstantBinary X (2*(n+1)) ≃+ ZMod 2) := by
  induction n with
  | zero =>
    intro K _ _ _ _ X _ p _ dim
    exact fourierIrreducibleProperCurveTop p (by simpa using dim)
  | succ e ih =>
    intro K _ _ _ _ X _ p _ dim
    let i := X.reductionι
    have : UniversalHomeomorphism i := inferInstanceAs (UniversalHomeomorphism X.nilradical.subschemeι)
    have dimR := ((Scheme.isHomeomorph_reductionι X).topologicalKrullDim_eq).trans dim
    obtain ⟨B,_,h,_,_,f,_,_,_,dimB,_,⟨cmpB⟩⟩ := fourierProperPencilModel (i ≫ p) (e+1) dimR
    obtain ⟨Y,C,_,_,_,_,ν,_,_,v,_,_,g,_,_,_,_,dimC,dimY,fibres,_,⟨cmpY⟩⟩ := fourierSteinPencilModel f (e+1) dimB
    let b := projectiveLine K ↘ Spec (.of K)
    have : IsProper b := projectiveLine_isProper_inst K
    let c := v ≫ b
    let E := SeparableClosure (C.residueField (genericPoint C))
    let T := AlgebraicClosure E
    let t := Spec.algebraMap E T ≫ geometricPoint (genericPoint C)
    let emb := (Spec.preimage (t ≫ c)).hom
    have : CharP T p₀ := charP_of_injective_ringHom emb.injective p₀
    have : NeZero (2 : T) := ⟨by simpa only [map_ofNat] using (map_ne_zero emb).mpr (NeZero.ne (2 : K))⟩
    have : IrreducibleSpace (pullback g t : Scheme.{0}) := fourierSteinPencil_genericFibre g
    have : IsProper (pullback.snd g t) := MorphismProperty.pullback_snd _ _ (inferInstanceAs (IsProper g))
    have generic := ih T (pullback g t) (pullback.snd g t) (fourierPencil_genericDimension c g (e+1) dimY dimC)
    obtain ⟨total⟩ := fourierPencilTop_of_closedStalks c g (e+1) dimC (fibres t)
      (closed K e Y C v g dimC dimY fibres) generic
    let H := sheafCompose X.reduction.smallEtaleTopology (forget₂ M AddCommGrpCat.{0}) ⋙
      Sheaf.functorH.{0} X.reduction.smallEtaleTopology (2*(e+1+1))
    exact ⟨(fourierModuleCohomologyUniversalHomeomorphism i (L X) _).trans
      ((H.mapIso (arithmeticPullbackConstant M i (N))).addCommGroupIsoToAddEquiv.trans
        (cmpB.trans (cmpY.trans total)))⟩

/-- On the geometric side of `Claim.fourierSupport` it suffices to specialize the high constant
binary direct images at closed points, in odd characteristic. -/
theorem geometricRanks_fourierSupport_of_steinClosed (E : EtaleData) (ι : EllipticArtinSchreier.Coeff →+* ℂ)
    (fourier : Claim.perverseFourierInput (E.withGeometricRanks ι))
    (closed : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 →
      ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K (ringChar k)] [NeZero (2 : K)],
        ∀ e, FourierSteinClosedVanishing K (e+1)) : Claim.fourierSupport (E.withGeometricRanks ι) := by
  apply geometricRanks_fourierSupport_of_steinPencilTop E ι fourier
  intro k _ _ odd e Y C _ _ _ _ v _ _ g _ _ _ dimC dimY fibres good
  have : NeZero (2 : Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  have : CharP (Alg k) (ringChar k) := (Algebra.charP_iff k (Alg k) _).mp (ringChar.charP k)
  let q := projectiveLine (Alg k) ↘ Spec (.of (Alg k))
  have : IsProper q := projectiveLine_isProper_inst (Alg k)
  obtain ⟨degree⟩ := fourierIrreducibleTop_of_steinClosed (ringChar k) (closed k odd) (e+1) (Alg k) Y (g ≫ v ≫ q) dimY
  exact ⟨Finite.of_injective degree degree.injective,(Nat.card_congr degree.toEquiv).trans_le (by simp)⟩

end DimensionGrowth
