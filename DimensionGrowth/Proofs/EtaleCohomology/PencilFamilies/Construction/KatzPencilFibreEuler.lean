/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzAmbientFieldExtension
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzPencilClosedFibre
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzPencilGenericFibre
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzPencilHighTwists
import Mathlib.RingTheory.PrincipalIdealDomain

/-! The fibrewise Hilbert criterion on the parameter line in Katz, Lemma 9. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Ample
namespace DimensionGrowth.Katz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Euler characteristic of a power of the total polarization restricted to a
chosen cartesian fibre. -/
@[expose] def pencilFibreEuler {R K : Type} [CommRing R] [Field K] {Y V : Scheme.{0}}
    (q : Y ⟶ Spec (.of R)) [IsProper q] (L : Y.Modules) [IsInvertibleModule Y L]
    (i : V ⟶ Y) (s : V ⟶ Spec (.of K)) {v : Spec (.of K) ⟶ Spec (.of R)}
    (sq : IsPullback i s q v) (j : ℕ) : ℤ :=
  have : IsProper s := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsProper) sq inferInstance
  have := restrictedPower_coherent s i L (j : ℤ)
  eulerCharacteristic K s ((Scheme.Modules.pullback i).obj (tensorPowModule Y L (j : ℤ)))

/-- Euler characteristic is independent of the chosen cartesian model of a fibre. -/
theorem pencilFibreEuler_eq_of_isPullback {R K : Type} [CommRing R] [Field K] {Y V W : Scheme.{0}}
    (q : Y ⟶ Spec (.of R)) [IsProper q] (L : Y.Modules) [IsInvertibleModule Y L]
    {i : V ⟶ Y} {s : V ⟶ Spec (.of K)} {a : W ⟶ Y} {b : W ⟶ Spec (.of K)}
    {v : Spec (.of K) ⟶ Spec (.of R)} (sv : IsPullback i s q v) (sw : IsPullback a b q v)
    (j : ℕ) : pencilFibreEuler q L i s sv j = pencilFibreEuler q L a b sw j := by
  let e := sv.isoPullback ≪≫ sw.isoPullback.symm
  have ha : e.hom ≫ a = i := by simp [e]
  have hb : e.hom ≫ b = s := by simp [e]
  have : IsProper b := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsProper) sw inferInstance
  have : IsProper s := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsProper) sv inferInstance
  let B := tensorPowModule Y L (j : ℤ)
  let D := (Scheme.Modules.pullback a).obj B
  have : D.IsCoherent := restrictedPower_coherent b a L _
  have := restrictedPower_coherent s i L (j : ℤ)
  let h : (Scheme.Modules.pullback e.hom).obj D ≅ (Scheme.Modules.pullback i).obj B :=
    (Scheme.Modules.pullbackComp e.hom a).app B ≪≫ eqToIso (congrArg (fun m ↦ (Scheme.Modules.pullback m).obj B) ha)
  exact eulerCharacteristic_overIso e s b hb D _ h

variable {k : Type} [Field k]
local notation "Lineₖ" => Spec (CommRingCat.of (Polynomial k))
local notation "π" => Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k))

private theorem pencilClosedRank_constants {V : Scheme.{0}} (q : V ⟶ (Lineₖ)) (D : V.Modules) :
    letI := Module.compHom Γ(D, ⊤) ((Scheme.ΓSpecIso (.of (Polynomial k))).inv ≫ q.appTop).hom
    letI := Module.compHom Γ(D, ⊤) (algebraMap k (Polynomial k))
    let a := Module.finrank k Γ(D, ⊤)
    letI := Module.compHom Γ(D, ⊤) ((Scheme.ΓSpecIso (.of k)).inv ≫ (q ≫ (π)).appTop).hom
    a = Module.finrank k Γ(D, ⊤) := by
  let rank (m : CommRingCat.of k ⟶ Γ(V, ⊤)) :=
    letI := Module.compHom Γ(D, ⊤) m.hom
    Module.finrank k Γ(D, ⊤)
  apply congrArg rank (show CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k) ≫
    (Scheme.ΓSpecIso (.of (Polynomial k))).inv ≫ q.appTop =
    (Scheme.ΓSpecIso (.of k)).inv ≫ (q ≫ (π)).appTop from ?_)
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc]

/-- In high degrees the rank at a rational closed parameter is the Euler
characteristic of the actual fibre in any cartesian presentation. -/
theorem eventually_sectionFibreRank_closed_euler {Y V : Scheme.{0}} (q : Y ⟶ (Lineₖ)) [IsProper q]
    (L : Y.Modules) [IsInvertibleModule Y L] (amp : IsAmple Y L)
    (t : k) (I : Ideal (Polynomial k)) [I.IsMaximal] (hI : I = RingHom.ker (Polynomial.evalRingHom t))
    (i : V ⟶ Y) (s : V ⟶ Spec (.of k)) (sq : IsPullback i s q (pencilParameter t)) :
    ∃ N : ℕ, ∀ j ≥ N, (sectionFibreRank q L j I : ℤ) = pencilFibreEuler q L i s sq j := by
  let r := Polynomial.X - Polynomial.C t
  let Z := @AlgebraicGeometry.zeroScheme Y (SheafOfModules.unit Y.ringCatSheaf) (pencilUnitInvertible Y)
    (((Scheme.ΓSpecIso (.of (Polynomial k))).inv ≫ q.appTop).hom r)
  let a := Z.subschemeι
  let b := (a ≫ q) ≫ (π)
  obtain ⟨e, he⟩ := pencilParameter_fibreIso q t
  have he' : e.hom ≫ a = pullback.fst q (pencilParameter t) := he
  have hb : e.hom ≫ b = pullback.snd q (pencilParameter t) := by
    change e.hom ≫ (a ≫ q) ≫ (π) = _
    rw [← Category.assoc, ← Category.assoc, he', pullback.condition, Category.assoc, pencilParameter_over, Category.comp_id]
  have sq' : IsPullback a b q (pencilParameter t) := by
    refine IsPullback.of_iso_pullback ?_ e.symm ?_ ?_
    · constructor
      rw [← cancel_epi e.hom, ← Category.assoc, ← Category.assoc, he', hb, pullback.condition]
    · change e.inv ≫ _ = _
      rw [Iso.inv_comp_eq, he']
    · change e.inv ≫ _ = _
      rw [Iso.inv_comp_eq, hb]
  have : IsProper b := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsProper) sq' inferInstance
  obtain ⟨N, hN⟩ := eventually_sectionFibreRank_closed q L amp t I hI
  obtain ⟨M, hM⟩ := eventually_restrictedPower_euler_eq_finrank b a L (sectionPolarization_ample a L amp)
  refine ⟨max N M, fun j hj ↦ ?_⟩
  let D := (Scheme.Modules.pullback a).obj (tensorPowModule Y L (j : ℤ))
  have h := (hN j (le_trans (le_max_left ..) hj)).trans (pencilClosedRank_constants (a ≫ q) D)
  exact (congrArg (fun z : ℕ ↦ (z : ℤ)) h).trans
    ((hM j (le_trans (le_max_right ..) hj)).symm.trans (pencilFibreEuler_eq_of_isPullback q L sq' sq j))


local notation "Kη" => Ideal.ResidueField (⊥ : Ideal (Polynomial k))
local notation "η" => Spec.map (CommRingCat.ofHom (algebraMap (Polynomial k) (Kη)))

/-- At the generic parameter, high section ranks of the total polarization
equal the Euler characteristic on any cartesian model of the fibre. -/
theorem eventually_sectionFibreRank_generic_euler {Y V : Scheme.{0}} (q : Y ⟶ (Lineₖ)) [IsProper q]
    (L : Y.Modules) [IsInvertibleModule Y L] (amp : IsAmple Y L)
    (i : V ⟶ Y) (s : V ⟶ Spec (.of (Kη))) (sq : IsPullback i s q (η)) :
    ∃ N : ℕ, ∀ j ≥ N, (sectionFibreRank q L j ⊥ : ℤ) = pencilFibreEuler q L i s sq j := by
  have : IsProper s := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsProper) sq inferInstance
  have : IsAffineHom i := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom) sq.flip
    (inferInstanceAs (IsAffineHom (η)))
  obtain ⟨N, hN⟩ := eventually_restrictedPower_euler_eq_finrank s i L (sectionPolarization_ample i L amp)
  refine ⟨N, fun j hj ↦ ?_⟩
  exact (congrArg (fun z : ℕ ↦ (z : ℤ)) (sectionFibreRank_generic q i s sq L j)).trans (hN j hj).symm

/-- If the Euler characteristics of high twists on each closed fibre of a
projective scheme over the geometric parameter line agree with those on the
generic fibre, the family is flat. The starting degree may depend on the point. -/
theorem projective_flat_of_fibreEuler [IsAlgClosed k] {Y V : Scheme.{0}} (q : Y ⟶ (Lineₖ))
    (hq : IsProjectiveMorphism q) (L : Y.Modules) [IsInvertibleModule Y L] (amp : IsAmple Y L)
    (i : V ⟶ Y) (s : V ⟶ Spec (.of (Kη))) (sq : IsPullback i s q (η))
    (W : k → Scheme.{0}) (a : ∀ t, W t ⟶ Y) (b : ∀ t, W t ⟶ Spec (.of k))
    (sw : ∀ t, IsPullback (a t) (b t) q (pencilParameter t))
    (same : have := isProper_of_isProjectiveMorphism q hq
      ∀ t : k, ∃ N : ℕ, ∀ j ≥ N, pencilFibreEuler q L (a t) (b t) (sw t) j = pencilFibreEuler q L i s sq j) :
    Flat q := by
  have := isProper_of_isProjectiveMorphism q hq
  obtain ⟨M, hM⟩ := eventually_sectionFibreRank_generic_euler q L amp i s sq
  apply projective_flat_of_sectionFibreRank q L hq amp
  intro I hp hn
  have : I.IsMaximal := IsPrime.to_maximal_ideal hn
  obtain ⟨t, ht⟩ := maximalIdeal_eq_ker_eval I this
  obtain ⟨N, hN⟩ := eventually_sectionFibreRank_closed_euler q L amp t I ht (a t) (b t) (sw t)
  obtain ⟨B, hB⟩ := same t
  refine ⟨max (max N M) B, fun j hj ↦ ?_⟩
  have h := (hN j (by omega)).trans ((hB j (by omega)).trans (hM j (by omega)).symm)
  exact_mod_cast h

end DimensionGrowth.Katz
