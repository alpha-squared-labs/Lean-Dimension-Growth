/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzPencilFibreEuler
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzSectionTorsion
import StacksFrontier.AlgebraicGeometry.CoherentKernel.Basic
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.RankSections
import StacksFrontier.AlgebraicGeometry.InvertibleRankOneScheme.Basic
import StacksFrontier.AlgebraicGeometry.SectionExtensionNoAmple.Annihilator

/-! The closed-fibre Hilbert polynomial criterion on the geometric parameter
line. No uniform degree of Serre vanishing across the closed points is required. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Stacks.Ample
open scoped nonZeroDivisors
namespace DimensionGrowth.Katz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- One denominator on the base kills torsion in the global sections of every
invertible sheaf. Take the product of the denominators on a finite affine
cover, where each line bundle has projective sections. -/
private theorem section_torsion_annihilator {R : Type} [CommRing R] [IsDomain R]
    {Y : Scheme.{0}} [IsNoetherian Y] (q : Y ⟶ Spec (.of R)) :
    ∃ r : R, r ≠ 0 ∧ ∀ (F : Y.Modules) [IsInvertibleModule Y F] [F.IsQuasicoherent],
      letI := Module.compHom Γ(F, ⊤) ((Scheme.ΓSpecIso (.of R)).inv ≫ q.appTop).hom
      ∀ x ∈ Submodule.torsion R Γ(F, ⊤), r • x = 0 := by
  classical
  obtain ⟨ι, hι, V, aff, hV, cov⟩ :=
    Stacks.SectionExtensionNoAmple.exists_finite_affine_cover (X := Y) (W := ⊤) isCompact_univ
  let := Fintype.ofFinite ι
  let u := (Scheme.ΓSpecIso (.of R)).inv ≫ q.appTop
  let ρ (i : ι) := u ≫ Y.presheaf.map (homOfLE (hV i)).op
  let (i : ι) : Algebra R Γ(Y, V i) := (ρ i).hom.toAlgebra
  have (i : ι) : IsNoetherianRing Γ(Y, V i) := IsLocallyNoetherian.component_noetherian ⟨_, aff i⟩
  choose d hd kill using fun i ↦ exists_projective_torsion_annihilator (R := R) (S := Γ(Y, V i))
  refine ⟨∏ i, d i, Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hd i), ?_⟩
  intro F _ _ x hx
  obtain ⟨a, ha⟩ := hx
  have rankOne := Stacks.InvertibleRankOneScheme.isFiniteLocallyFreeOfRank_one_of_isInvertibleModule Y F
  have : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree F := by
    obtain ⟨g, hg, rank⟩ := rankOne.exists_isFiniteLocallyFreeOfRankData
    exact ⟨⟨g, hg, ⟨fun i ↦ ⟨Finite.of_equiv (Fin 1) (rank i).some.symm⟩⟩⟩⟩
  refine TopCat.Sheaf.eq_of_locally_eq' (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf Ab Y)
    V ⊤ (fun i ↦ homOfLE (hV i)) cov _ _ fun i ↦ ?_
  change F.presheaf.map _ (u.hom (∏ i, d i) • x) = F.presheaf.map _ 0
  rw [Scheme.Modules.map_smul, map_zero]
  let y : Γ(F, V i) := F.presheaf.map (homOfLE (hV i)).op x
  have hy : (ρ i).hom (a : R) • y = 0 := by
    have hh := congrArg (F.presheaf.map (homOfLE (hV i)).op)
      (show u.hom (a : R) • x = 0 from ha)
    dsimp [ρ, y]
    simpa only [Scheme.Modules.map_smul, map_zero] using hh
  have := (AlgebraicGeometry.SheafOfModules.module_finite_and_projective_sections F ⟨_, aff i⟩).2
  have hz := kill i Γ(F, V i) (a : R) (nonZeroDivisors.coe_ne_zero a) y hy
  change (ρ i).hom (∏ j, d j) • y = 0
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul, mul_smul,
    show (ρ i).hom (d i) • y = 0 from hz, smul_zero]

variable {k : Type} [Field k]
local notation "Lineₖ" => Spec (CommRingCat.of (Polynomial k))

/-- A single closed parameter has generic section rank in *all* degrees. -/
private theorem exists_closed_sectionFibreRank [Infinite k] {Y : Scheme.{0}}
    (q : Y ⟶ (Lineₖ)) (hq : IsProjectiveMorphism q) (L : Y.Modules) [IsInvertibleModule Y L] :
    ∃ t : k, have := RingHom.ker_isPrime (Polynomial.evalRingHom t)
      ∀ j : ℕ, sectionFibreRank q L j (RingHom.ker (Polynomial.evalRingHom t)) =
      sectionFibreRank q L j ⊥ := by
  have := isProper_of_isProjectiveMorphism q hq
  have := LocallyOfFiniteType.isLocallyNoetherian q
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace q
  have : IsNoetherian Y := ⟨⟩
  obtain ⟨r, hr, kill⟩ := section_torsion_annihilator q
  obtain ⟨t, ht⟩ : ∃ t : k, r.eval t ≠ 0 := by
    by_contra! h
    exact hr (Polynomial.funext (by simpa using h))
  have := RingHom.ker_isPrime (Polynomial.evalRingHom t)
  refine ⟨t, fun j ↦ ?_⟩
  let B := tensorPowModule Y L (j : ℤ)
  have hB : IsInvertibleModule Y B := isInvertibleModule_tensorPowModule Y L _
  have hc : B.IsCoherent := Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible (X := Y) B
  let := Module.compHom Γ(B, ⊤) ((Scheme.ΓSpecIso (.of (Polynomial k))).inv ≫ q.appTop).hom
  have := projective_sections_finite q hq B hc
  have h := kill B
  rw [sectionFibreRank_eq_power, sectionFibreRank_eq_power]
  exact (finrank_fibre_of_torsion_annihilator _ r h _ ht).trans
    (finrank_fibre_of_torsion_annihilator _ r h ⊥ (by simpa using hr)).symm

/-- A projective family over the affine line over an algebraically closed field
is flat if the polarized Euler characteristics of its closed fibres agree in
all sufficiently large degrees at each point. -/
theorem projective_flat_of_closedFibreEuler [IsAlgClosed k] {Y : Scheme.{0}}
    (q : Y ⟶ (Lineₖ)) (hq : IsProjectiveMorphism q) (L : Y.Modules) [IsInvertibleModule Y L]
    (amp : IsAmple Y L) (W : k → Scheme.{0}) (a : ∀ t, W t ⟶ Y) (b : ∀ t, W t ⟶ Spec (.of k))
    (sq : ∀ t, IsPullback (a t) (b t) q (pencilParameter t)) (χ : ℕ → ℤ)
    (same : have := isProper_of_isProjectiveMorphism q hq
      ∀ t : k, ∃ N : ℕ, ∀ j ≥ N, pencilFibreEuler q L (a t) (b t) (sq t) j = χ j) :
    Flat q := by
  have := isProper_of_isProjectiveMorphism q hq
  obtain ⟨u, hu⟩ := exists_closed_sectionFibreRank q hq L
  have compare (t : k) (p : Ideal (Polynomial k)) [p.IsMaximal] (hp : p = RingHom.ker (Polynomial.evalRingHom t)) :
      ∃ N : ℕ, ∀ j ≥ N, (sectionFibreRank q L j p : ℤ) = χ j := by
    obtain ⟨N, hN⟩ := eventually_sectionFibreRank_closed_euler q L amp t p hp (a t) (b t) (sq t)
    obtain ⟨M, hM⟩ := same t
    exact ⟨max N M, fun j hj ↦ (hN j (by omega)).trans (hM j (by omega))⟩
  have := RingHom.ker_isMaximal_of_surjective (Polynomial.evalRingHom u) (Polynomial.eval_surjective u)
  obtain ⟨N, hN⟩ := compare u _ rfl
  apply projective_flat_of_sectionFibreRank q L hq amp
  intro p hp hn
  have : p.IsMaximal := hp.isMaximal hn
  obtain ⟨t, ht⟩ := maximalIdeal_eq_ker_eval p this
  obtain ⟨M, hM⟩ := compare t p ht
  refine ⟨max M N, fun j hj ↦ ?_⟩
  rw [← hu j]
  exact_mod_cast (hM j (by omega)).trans (hN j (by omega)).symm

end DimensionGrowth.Katz
