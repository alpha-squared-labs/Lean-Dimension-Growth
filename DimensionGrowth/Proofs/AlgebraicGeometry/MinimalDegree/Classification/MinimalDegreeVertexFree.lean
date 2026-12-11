/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeCubics
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalCubicVertexReduction
import all DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeSmallCodimension

/-! Del Pezzo–Bertini for cones with a projective vertex reduces to the
same classification for their bases in the original projective embedding. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem veroneseCone_cylinder {k : Type} [Field k] {n : ℕ} {B : Set (Vec k n)}
    (model : veroneseCone B) : veroneseCone (Fin.tail ⁻¹' B) := by
  obtain ⟨v,L,eq⟩ := model
  let split (m : ℕ) := Fin.consLinearEquiv k (fun _ : Fin (m+1) ↦ k)
  let E := (((split n).symm.trans ((LinearEquiv.refl k k).prodCongr L)).trans
    (LinearEquiv.prodAssoc k k (Vec k v) (Vec k 6)).symm).trans
      ((split v).prodCongr (LinearEquiv.refl k _))
  exact ⟨v+1,E,by rw [eq];rfl⟩

theorem veroneseCone_of_preimage_frame {k : Type} [Field k] {n : ℕ} (S : Set (Vec k n))
    (E : Vec k n ≃ₗ[k] Vec k n) (model : veroneseCone (E ⁻¹' S)) : veroneseCone S := by
  obtain ⟨v,L,eq⟩ := model
  refine ⟨v,E.symm.trans L,Set.ext fun x ↦ ?_⟩
  simpa only [Set.mem_preimage,Set.mem_ofPred_eq,LinearEquiv.apply_symm_apply,LinearEquiv.trans_apply] using
    Set.ext_iff.mp eq (E.symm x)

/-- A cone of minimal degree over a curve is a rational normal scroll in
its given embedding. The translation space may be specified in any frame. -/
theorem minimalDegree_largeVertex_scroll {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {n d δ : ℕ} (S : Set (Vec k n)) (closed : closedCone S)
    (prime : (vanishingIdeal k S).IsPrime) (span : Submodule.span k S=⊤)
    (deg : coneDegree S d δ) (ambient : d+δ=n) (pos : 0<d)
    (W : Submodule k (Vec k n)) (rank : d≤finrank k W+1)
    (moves : ∀ v∈W,∀ x∈S,x+v∈S) : scroll S := by
  have positive := embeddedDegree_positive _ deg
  obtain rfl : n=δ+d := by omega
  clear ambient
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases baseCase : d=0
    · subst d
      exact minimalDegree_curve_scroll closed prime span deg positive rfl
    have nonzero : W≠⊥ := by rintro rfl;rw [finrank_bot] at rank;omega
    obtain ⟨v,member,nz⟩ := (Submodule.ne_bot_iff _).mp nonzero
    obtain ⟨B,cl,p,sp,degree,E,cyl⟩ := spanningCone_vertexSection (n:=δ+d) closed prime span deg v nz
      (fun a ↦ moves _ (W.smul_mem a member))
    let tail := LinearMap.funLeft k k (Fin.succ : Fin (δ+d) → Fin (δ+d+1))
    let L := tail.comp E.symm.toLinearMap
    have onto : Function.Surjective L := (LinearMap.funLeft_surjective_of_injective k k _ (Fin.succ_injective _)).comp E.symm.surjective
    have pre (x : Vec k (δ+d+1)) : x∈S ↔ L x∈B := by
      change x∈S ↔ Fin.tail (E.symm x)∈B
      simpa only [Set.mem_preimage,LinearEquiv.apply_symm_apply] using Set.ext_iff.mp cyl (E.symm x)
    let R := L.comp W.subtype
    have total := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at total
    have kernel : finrank k R.ker≤finrank k L.ker := by
      rw [←Submodule.finrank_map_subtype_eq W R.ker,show R=L.comp W.subtype from rfl,
        LinearMap.ker_comp,Submodule.map_comap_subtype]
      exact Submodule.finrank_mono inf_le_right
    have dim := R.finrank_range_add_finrank_ker
    have stable (u) (hu : u∈R.range) (y) (hy : y∈B) : y+u∈B := by
      obtain ⟨w,rfl⟩ := hu
      obtain ⟨x,rfl⟩ := onto y
      exact (show L (x+w.val)=L x+R w from L.map_add ..) ▸
        (pre _).mp (moves w.val w.property x ((pre x).mpr hy))
    have remaining : d≤finrank k R.range+1 := by omega
    have model : scroll B := ih (by omega) B cl p sp degree R.range remaining stable
    exact scroll_of_preimage_frame S E (cyl.symm ▸ scroll_cylinder model)

/-- Taking sections by translation vertices reduces the classification
in a fixed degree to its vertex-free case without increasing that degree. -/
theorem minimalDegree_fixedDegree_of_vertexFreeClassification {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {δ : ℕ} (high : 4≤δ)
    (core : ∀ (n d : ℕ) (S : Set (Vec k n)),closedCone S → (vanishingIdeal k S).IsPrime →
      Submodule.span k S=⊤ → coneDegree S d δ → d+δ=n → 2≤d →
      (∀ v : Vec k n,(∀ a : k,∀ x∈S,x+a • v∈S) → v=0) → scroll S ∨ veroneseCone S)
    {n d : ℕ} (S : Set (Vec k n)) (cl : closedCone S) (p : (vanishingIdeal k S).IsPrime)
    (sp : Submodule.span k S=⊤) (deg : coneDegree S d δ) (ambient : d+δ=n) (dim : 2≤d) :
    scroll S ∨ veroneseCone S := by
  obtain rfl : n=δ+d := by omega
  clear ambient
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases trivialVertex : ∀ v : Vec k (δ+(d+1)),(∀ a : k,∀ x∈S,x+a • v∈S) → v=0
    · exact core _ _ S cl p sp deg (by omega) dim trivialVertex
    push Not at trivialVertex
    obtain ⟨v,moves,nz⟩ := trivialVertex
    obtain ⟨B,closed,prime,span,degree,E,cyl⟩ :=
      spanningCone_vertexSection (n:=δ+d) cl p sp deg v nz moves
    have base : scroll B ∨ veroneseCone B := by
      by_cases surface : 2≤d
      · exact ih surface B closed prime span degree
      have one : d=1 := by omega
      subst d
      exact Or.inl (minimalDegree_curve_scroll closed prime span degree (by omega) (by omega))
    rcases base with scrollB|veroneseB
    · exact Or.inl (scroll_of_preimage_frame S E (cyl.symm ▸ scroll_cylinder scrollB))
    · exact Or.inr (veroneseCone_of_preimage_frame S E (cyl.symm ▸ veroneseCone_cylinder veroneseB))

/-- For `Claim.minimalDegree` it suffices to classify varieties of projective dimension at
least two and degree at least four with trivial translation vertex. Repeated vertex sections
preserve the embedded degree. -/
theorem minimalDegree_of_vertexFreeClassification
    (core : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n d δ : ℕ) (S : Set (Vec k n)),
      closedCone S → (vanishingIdeal k S).IsPrime → Submodule.span k S=⊤ → coneDegree S d δ →
      d+δ=n → 2≤d → 4≤δ → (∀ v : Vec k n,(∀ a : k,∀ x∈S,x+a • v∈S) → v=0) →
      scroll S ∨ veroneseCone S) : Claim.minimalDegree := by
  apply minimalDegree_of_higherDegreeClassification
  intro k _ _ _ n d δ S cl p sp deg ambient dim high
  exact minimalDegree_fixedDegree_of_vertexFreeClassification high
    (fun n d S cl p sp deg size dim vertex ↦ core k n d δ S cl p sp deg size dim high vertex)
    S cl p sp deg ambient dim

end DimensionGrowth
