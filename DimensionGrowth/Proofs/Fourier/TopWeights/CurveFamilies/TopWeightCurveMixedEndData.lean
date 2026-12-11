/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightBlockPointTraces
public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightCurveMomentPowers
public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightCurveFieldPointTraces
public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightCurveStalkMultiplicity

/-! End moment data of the selected weight of an actual mixed lisse curve
representation over a finite extension of the adic coefficient field. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Stacks.EtaleCohomology Stacks.Frobenius Matrix
namespace DimensionGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable {k : Type} [Field k] [Fintype k] {p n : ℕ}
  (H : EtaleData) (A : Phase k p n) (ψ : AddChar k ℂ) (i : ℕ) (S : Set (Vec (Alg k) p))
  (F : ℕ → TopWeightExtension k) {K : Type} [Field K] [Fintype K]
  [∀ m, Algebra K (F m).carrier]
  (degree : ∀ m, 0 < m → Module.finrank K (F m).carrier = m)
  (B : BigEtaleSite.{0}) (X : B.Scheme) [IsNoetherian X.obj] [ConnectedSpace X.obj]
  (f : X.obj ⟶ Spec (.of K)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  [SmoothOfRelativeDimension 1 f] [IsAffine X.obj]
  [ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap K (Alg K)))))]
  (J : CompactificationOf (Over.mk f)) (b q : ℕ) [Fact b.Prime] [CharP K b] (hcard : Fintype.card K = b^q)
  (hℓ : 2 ≠ b) (ι : ℚ_[2] →+* ℂ) (x : GeometricPoint X.obj) {r : ℕ}
  (ρ : EtaleFundamentalGroup X.obj x →* GL (Fin r) ℚ_[2]) (cont : Continuous ρ)
local notation "E" m:arg => (F (m)).carrier
local notation "Z" y:arg => ((ρ (geometricFrobeniusFamily f x y)).val.charpoly.map ι).roots

local notation "Q" => (Fintype.card K : ℝ)
local notation "Frob" y:arg => geometricFrobeniusFamily f x y
local notation "selected" y:arg => (Z y).filter (fun z ↦ ‖z‖ = ((Q)^((i:ℝ)/2))^residueDegree f (y).val)

include degree J hcard hℓ cont in
/-- On an affine curve with a rational point, matching all parameters to
field-valued points and their retained roots to the powers of the mixed
representation at the corresponding closed point gives the complete `Claim.detectTopWeight`
End datum. Only a single nonempty retained stalk is needed. -/
theorem topWeightEndomorphismData_of_mixedCurveStratum (s : closedPoints X.obj) (one : residueDegree f s.val = 1)
    (w : ℤ) (mixed : IsPointwiseMixedOfWeightLE f x (b^q) ι w ρ) (realizable : IsIotaRealizable f x ι ρ)
    (positive : ∃ y : closedPoints X.obj, 0 < (selected y).card)
    (parameters : ∀ m, 0 < m → ↥((F m).points S) ≃ fieldValuedPoints f (E m))
    (spectrum : ∀ m (hm : 0 < m) (v : (F m).points S),
      let y := topWeightClosedPointOfFieldPoint f (E m) (parameters m hm v)
      (H.eigenvalues A ψ (F m).embedding v.val i).filter (fun z ↦ ‖z‖ = (residueSize (E m))^((i:ℝ)/2)) =
        (selected y).map (· ^ (m / residueDegree f y.val))) :
    Nonempty (TopWeightEndomorphismData H A ψ i 1 S) := by
  classical
  obtain ⟨L,d,Bas,θ,blocks,dims,σ,cσ,β,agree,pol,norms,bounds,tate⟩ :=
    curveFrobenius_pureBlockHomSpectra B X f J b q hcard hℓ x s one ρ cont ι w mixed realizable
  let : FiniteDimensional ℚ_[2] L := Module.Finite.of_basis Bas
  let I := ↥(Finset.univ.filter fun t : blocks ↦ β t = (i:ℤ))
  have picked (a : I) : β a.val = (i:ℤ) := (Finset.mem_filter.mp a.property).2
  let P (t : I × I) := kroneckerRepresentation (contragredient (σ t.1.val)) (σ t.2.val)
  have ct (t : I × I) : Continuous (restrictScalarsRep Bas (P t)) :=
    continuous_restrictScalarsRep_kroneckerRepresentation Bas
      (continuous_restrictScalarsRep_contragredient Bas (cσ t.1.val)) (cσ t.2.val)
  let roots (t : I × I) (a : ℤ) := (coefficientCompactPolynomial B X f J b q hcard hℓ x L Bas (P t) (ct t) θ a).roots
  have comp : θ.comp (algebraMap ℚ_[2] L) = ι := RingHom.ext agree
  have split (y : closedPoints X.obj) : (selected y) = ∑ a : I, ((σ a.val (Frob y)).val.charpoly.map θ).roots := by
    have eq := congrArg (Polynomial.map θ) (pol (Frob y))
    rw [Polynomial.map_map,comp,Polynomial.map_prod] at eq
    rw [eq]
    apply filteredBlockRoots _ (fun t ↦ ((σ t (Frob y)).val.charpoly_monic.map θ).ne_zero) β (i:ℤ)
      (by exact_mod_cast Fintype.one_lt_card (α := K)) (residueDegree_pos f y.val y.property)
    intro t z hz
    simpa only [hcard] using (norms t).2.2 y z hz
  have selectedPos : Nonempty I := by
    by_contra! empty
    obtain ⟨y,pos⟩ := positive
    rw [split] at pos
    simp at pos
  have size (N : ℕ) (pos : 0 < N) : residueSize (E N) = (Q)^N := by
    change (Fintype.card (E N) : ℝ) = _
    rw [Module.card_eq_pow_finrank (K := K),degree N pos,Nat.cast_pow]
  apply topWeightEndomorphismData_of_curveMomentPowers H A ψ i S F (Q) (by positivity) size
    (fun t ↦ roots t 2) (fun t ↦ roots t 1)
  · intro t z hz
    exact (bounds t.1.val t.2.val ((picked t.1).trans (picked t.2).symm)).2 z hz
  · intro t z hz
    exact ((bounds t.1.val t.2.val ((picked t.1).trans (picked t.2).symm)).1 z hz).2
  · obtain ⟨a⟩ := selectedPos
    exact ⟨(a,a),_,tate a.val⟩
  · intro N pos
    let e := parameters N pos
    let : Fintype (fieldValuedPoints f (E N)) := Fintype.ofEquiv _ e
    let point (v : fieldValuedPoints f (E N)) := topWeightClosedPointOfFieldPoint f (E N) v
    let power (t : I × I) (v : fieldValuedPoints f (E N)) :=
      θ (((P t (Frob (point v))).val ^ (N / residueDegree f (point v).val)).trace)
    have atPoint (v : (F N).points S) : (F N).endTrace H A ψ i v.val = ∑ t : I × I, power t (e v) := by
      let y := point (e v)
      have h := selectedBlock_endPowerTrace (fun a : I ↦ dims a.val) (fun a : I ↦ σ a.val) θ
        (Frob y) (selected y) (split y) (N / residueDegree f y.val)
      change topWeightEndTrace _ _ _ = _
      simpa only [topWeightEndTrace,spectrum N pos v,Multiset.map_map,Function.comp_def,inv_pow] using h
    rw [← Finset.sum_coe_sort ((F N).points S),Finset.sum_congr rfl (fun v _ ↦ atPoint v),Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [Equiv.sum_comp e (power t),← finsum_eq_sum_of_fintype]
    exact coefficientCurve_fieldPointPowerTrace B X f J b q hcard hℓ x L Bas (P t) (ct t) θ (E N) N pos (degree N pos)

local notation "stalkRoots" G:arg y:arg =>
  ((LAdicSheaf.rationalStalkFrobenius B X 2 G (y).val (finite_residueField f (y).val (y).property)).charpoly.map ι).roots
local notation "selectedStalk" G:arg y:arg =>
  (stalkRoots G y).filter (fun z ↦ ‖z‖ = ((Q)^((i:ℝ)/2))^residueDegree f (y).val)

include degree J hcard hℓ x in
/-- The dimension-one End datum directly for a lisse mixed realizable sheaf on
the curve, including a compact higher direct image which satisfies these inputs. -/
theorem topWeightEndomorphismData_of_lisseMixedCurveStratum (s : closedPoints X.obj) (one : residueDegree f s.val = 1)
    (G : LAdicSheaf.{0,1} B X 2) (lisse : G.IsLisse) (w : ℤ)
    (mixed : LAdicSheaf.IsPointwiseMixedOfWeightLE B X 2 f G (b^q) ι w)
    (realizable : LAdicSheaf.IsIotaRealizable B X 2 f G ι)
    (positive : ∃ y : closedPoints X.obj, 0 < (selectedStalk G y).card)
    (parameters : ∀ m, 0 < m → ↥((F m).points S) ≃ fieldValuedPoints f (E m))
    (spectrum : ∀ m (hm : 0 < m) (v : (F m).points S),
      let y := topWeightClosedPointOfFieldPoint f (E m) (parameters m hm v)
      (H.eigenvalues A ψ (F m).embedding v.val i).filter (fun z ↦ ‖z‖ = (residueSize (E m))^((i:ℝ)/2)) =
        (selectedStalk G y).map (· ^ (m / residueDegree f y.val))) :
    Nonempty (TopWeightEndomorphismData H A ψ i 1 S) := by
  obtain ⟨r',σ,cσ,mix,real,poly⟩ := lisseSheaf_mixedRepresentation B X 2 f x G lisse (b^q) ι w mixed realizable
  refine topWeightEndomorphismData_of_mixedCurveStratum H A ψ i S F degree B X f J b q hcard hℓ ι x
    σ cσ s one w mix real ?_ parameters ?_
  · obtain ⟨y,pos⟩ := positive
    exact ⟨y,by rwa [← poly y]⟩
  · intro m pos v
    simpa only [poly] using spectrum m pos v

end DimensionGrowth
