/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleCofiniteAbelDegree
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Models.EtaleCurveFiniteGenericMap
public import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-! A nonempty open family of sections with one marked zero and an even
residual zero divisor suffices to divide all degree-zero divisor classes.
The local condition is an inequality of Weil divisors. The product formula
forces equality, including at points outside the marked support. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open DimensionGrowth.DivisorMoving
open TauCeti.AlgebraicGeometry (WeilDivisor)

namespace DimensionGrowth.EtaleCompactSections

variable {k : Type} [Field k] [IsAlgClosed k] {C : Scheme.{0}} [IsIntegral C] [IsNoetherian C]
  (f : C ⟶ Spec (.of k)) [IsProper f] [SmoothOfRelativeDimension 1 f]
  (dim : topologicalKrullDim C = 1)
local notation "W" => WeilDivisor (closedPoints C)
local notation "p" => ordinaryClosedPrincipalDivisor C dim

include f in
/-- Contact inequalities at every point outside a finite exceptional set
imply two-divisibility for the entire degree-zero class group. Degree
zero of a principal divisor makes the effective residual divisor vanish. -/
theorem ordinaryDegreeZero_divide_of_cofiniteContact
    {ι : Type} [Fintype ι] (bad : Finset (closedPoints C)) (o : closedPoints C) (b : ι → closedPoints C)
    (contact : ∀ x : closedPoints C, x ∉ bad →
      ∃ (y : ι → closedPoints C) (a : Additive C.functionFieldˣ),
        WeilDivisor.ofPoint x + 2 • ∑ i, WeilDivisor.ofPoint (y i) ≤
          WeilDivisor.ofPoint o + 2 • ∑ i, WeilDivisor.ofPoint (b i) + p a)
    (D : W) (hD : WeilDivisor.degree D = 0) :
    ∃ (E : W) (a : Additive C.functionFieldˣ), D = 2 • E + p a := by
  classical
  have principal := properCurve_principalDivisor_degree f dim (fun x ↦
    smoothCartier_closedPointDVR f x.val x.property)
  let q := QuotientAddGroup.mk' (p).range
  let dbl := nsmulAddMonoidHom (α := W ⧸ (p).range) 2
  have kills (a) : q (p a) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨a,rfl⟩
  have pairs (x : closedPoints C) (hx : x ∉ bad) : q (WeilDivisor.pointDifference x o) ∈ dbl.range := by
    obtain ⟨y,a,order⟩ := contact x hx
    let B : W := ∑ i, WeilDivisor.ofPoint (b i)
    let Y : W := ∑ i, WeilDivisor.ofPoint (y i)
    let T := WeilDivisor.ofPoint o + 2 • B + p a - (WeilDivisor.ofPoint x + 2 • Y)
    have eq : T = 0 := WeilDivisor.eq_zero_of_degree_eq_zero (sub_nonneg.mpr order)
      (by simp [T,B,Y,principal])
    have diff : WeilDivisor.pointDifference x o = 2 • (B - Y) + p a := by
      change WeilDivisor.ofPoint o + 2 • B + p a - (WeilDivisor.ofPoint x + 2 • Y) = 0 at eq
      unfold WeilDivisor.pointDifference
      rw [sub_eq_zero] at eq
      calc
        _ = (WeilDivisor.ofPoint x + 2 • Y) - (WeilDivisor.ofPoint o + 2 • Y) := by abel
        _ = _ := by rw [← eq]; abel
    refine ⟨q (B - Y),?_⟩
    rw [diff,map_add,map_nsmul,kills,add_zero]
    rfl
  have : C.IsSeparated := ⟨by rw [← terminal.comp_from f]; infer_instance⟩
  let (x : bad) : IsDiscreteValuationRing (C.presheaf.stalk x.val.val) :=
    smoothCartier_closedPointDVR f x.val.val x.val.property
  obtain ⟨Q,hQ⟩ := degreeZero_mem_of_cofinite_pointDifferences p (ordinaryClosedPrincipalDivisor_coeff C dim)
    q dbl.range kills principal o bad pairs D hD
  obtain ⟨E,hE⟩ := QuotientAddGroup.mk'_surjective (p).range Q
  have eq : q (D - (2 : ℕ) • E) = 0 := by
    rw [map_sub,map_nsmul,hE]
    exact sub_eq_zero.mpr hQ.symm
  obtain ⟨a,ha⟩ := (QuotientAddGroup.eq_zero_iff _).mp eq
  exact ⟨E,a,by rw [ha]; abel⟩

/-- Double zeros count with multiplicity. Repeated marked points are allowed
when the stated lower bound holds at the resulting combined multiplicity. -/
theorem ordinaryDegreeZero_divide_of_doubleContact
    {Z : Scheme.{0}} (ρ : Z ⟶ C) [LocallyOfFiniteType ρ] [Nonempty Z]
    (openImage : IsOpen (Set.range ρ)) (o : closedPoints C) {m : ℕ} (b : Fin m → closedPoints C)
    (contact : ∀ (x : closedPoints C) (z : Spec (.of k) ⟶ Z), z ≫ ρ = pointOfClosedPoint f x.val x.property →
      ∃ (y : Fin m → closedPoints C) (a : Additive C.functionFieldˣ),
        WeilDivisor.ofPoint x + 2 • ∑ i, WeilDivisor.ofPoint (y i) ≤
          WeilDivisor.ofPoint o + 2 • ∑ i, WeilDivisor.ofPoint (b i) + p a)
    (D : W) (hD : WeilDivisor.degree D = 0) :
    ∃ (E : W) (a : Additive C.functionFieldˣ), D = 2 • E + p a := by
  classical
  have gen : genericPoint C ∈ Set.range ρ :=
    ((genericPoint_spec C).mem_open_set_iff openImage).mpr (by simpa using Set.range_nonempty ρ)
  have fin := integralCurve_finite_closed_subset dim (Set.range ρ)ᶜ openImage.isClosed_compl
    (fun h ↦ h gen)
  let bad := (fin.preimage (f := fun x : closedPoints C ↦ x.val) Subtype.val_injective.injOn).toFinset
  apply ordinaryDegreeZero_divide_of_cofiniteContact f dim bad o b _ D hD
  intro x hx
  have mem : x.val ∈ Set.range ρ := by simpa [bad] using hx
  obtain ⟨z,hz⟩ := (ρ.exists_comp_eq_iff_mem_range (pointOfClosedPoint f x.val x.property)).mpr
    ((pointOfClosedPoint_apply f x.val x.property (IsLocalRing.closedPoint k)).symm ▸ mem)
  exact contact x z hz

/-- The corresponding compactly supported degree for every finite
puncturing, using the actual mod-two étale Cartier class map. -/
def compactDegreeOfDoubleContact [NeZero (2 : k)] {U : Scheme.{0}} (j : U ⟶ C)
    [IsOpenImmersion j] [Finite {x : C // x ∉ Set.range j}]
    {Z : Scheme.{0}} (ρ : Z ⟶ C) [LocallyOfFiniteType ρ] [Nonempty Z]
    (openImage : IsOpen (Set.range ρ)) (o : closedPoints C) {m : ℕ} (b : Fin m → closedPoints C)
    (contact : ∀ (x : closedPoints C) (z : Spec (.of k) ⟶ Z), z ≫ ρ = pointOfClosedPoint f x.val x.property →
      ∃ (y : Fin m → closedPoints C) (a : Additive C.functionFieldˣ),
        WeilDivisor.ofPoint x + 2 • ∑ i, WeilDivisor.ofPoint (y i) ≤
          WeilDivisor.ofPoint o + 2 • ∑ i, WeilDivisor.ofPoint (b i) + p a) :
    compactCohomology j (constantModTwoModule U) 2 ≃+ ZMod 2 := by
  let e := smoothCurveCartierWeilEquiv f dim
  let deg := WeilDivisor.degree.comp e.toAddMonoidHom
  have principal (a) : deg (principalEtaleCartierDivisor C a) = 0 := by
    change WeilDivisor.degree (e (principalEtaleCartierDivisor C a)) = 0
    rw [smoothCurveCartierWeilEquiv_principalDivisor]
    exact properCurve_principalDivisor_degree f dim (fun x ↦ smoothCartier_closedPointDVR f x.val x.property) a
  have one : deg (e.symm (WeilDivisor.ofPoint o)) = 1 := by
    change WeilDivisor.degree (e (e.symm _)) = 1
    rw [AddEquiv.apply_symm_apply,WeilDivisor.degree_ofPoint]
  refine geometricCompactCartierDegree f dim j deg principal one ?_ (twoUnit_of_base f)
  intro d hd
  obtain ⟨B,a,eq⟩ := ordinaryDegreeZero_divide_of_doubleContact f dim ρ openImage o b contact (e d) hd
  refine ⟨e.symm B,a,e.injective ?_⟩
  rw [map_add,map_nsmul,AddEquiv.apply_symm_apply,
    show e (principalEtaleCartierDivisor C a) = p a from smoothCurveCartierWeilEquiv_principalDivisor f dim a]
  exact eq

end DimensionGrowth.EtaleCompactSections
