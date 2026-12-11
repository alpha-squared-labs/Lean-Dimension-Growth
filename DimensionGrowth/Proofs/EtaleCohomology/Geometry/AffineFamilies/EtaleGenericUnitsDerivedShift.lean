/-
The short-exact-sequence resolution and shift are adapted from Tau Ceti,
CategoryTheory/Abelian/{Injective/Resolution,RightDerived}.lean,
copyright 2026 the Tau Ceti contributors, Apache 2.0.
-/
module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Homology.Augment
public import TauCeti.Algebra.Homology.Single.Kernel

/-! Dimension shifting for injective resolutions at the project's mathlib revision. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace DimensionGrowth.EtaleBrauerLeray
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
private abbrev seed {Z : C} (R : InjectiveResolution Z) : Z ⟶ R.cocomplex.X 0 := R.ι.f 0

@[reassoc (attr := simp)] private theorem seed_d {Z : C} (R : InjectiveResolution Z) :
    seed R ≫ R.cocomplex.d 0 1 = 0 := R.ι_f_zero_comp_complex_d

variable {S : ShortComplex C} (hS : S.ShortExact) [Injective S.X₂] (R : InjectiveResolution S.X₃)

private def extendedResolution : InjectiveResolution S.X₁ where
  cocomplex := R.cocomplex.augment (S.g ≫ seed R) (by simp)
  injective n := by cases n <;> dsimp <;> infer_instance
  ι := (CochainComplex.fromSingle₀Equiv _ _).symm ⟨S.f, (S.zero_assoc _).trans zero_comp⟩
  quasiIso := ⟨fun n => by
    rcases n with _ | _ | n
    · rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2
          ⟨(ShortComplex.exact_iff_of_epi_of_isIso_of_mono
            ({ τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := (seed R) } :
              S ⟶ ShortComplex.mk S.f (S.g ≫ seed R) (by simp))).1 hS.exact, hS.mono_f⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by
            dsimp
            simp only [Category.id_comp]
            -- `S.X₂` is the degree `0` object of the augmented complex only up to unfolding
            -- `augment`, so `simp` can neither cancel `𝟙 S.X₂` nor rewrite the component
            exact ((Category.comp_id _).trans (CochainComplex.fromSingle₀Equiv_symm_apply_f_zero
              (C := R.cocomplex.augment (S.g ≫ seed R) (by simp)) S.f _)).symm)
          (by simp)
      -- the differentials into and out of degree `0` vanish, between objects which are those of
      -- the short complexes only up to unfolding `single₀` and `augment`
      all_goals rfl
    · rw [quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ _),
        HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp)]
      have : Epi S.g := hS.epi_g
      exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
        ({ τ₁ := S.g, τ₂ := 𝟙 _, τ₃ := 𝟙 _ } :
          ShortComplex.mk (S.g ≫ seed R) (R.cocomplex.d 0 1) (by simp) ⟶
            ShortComplex.mk (seed R) (R.cocomplex.d 0 1) (seed_d R))).2 (R.exact₀)
    · rw [quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ _),
        HomologicalComplex.exactAt_iff' _ (n + 1) (n + 2) (n + 3) (by simp) (by simp)]
      exact R.exact_succ n⟩

/-- In positive degrees a short exact sequence with injective middle object shifts
the actual right derived functors of an additive functor by one. -/
@[no_expose] def injectiveQuotientShift [EnoughInjectives C] (G : C ⥤ D) [G.Additive] (n : ℕ) :
    (G.rightDerived (n+2)).obj S.X₁ ≅ (G.rightDerived (n+1)).obj S.X₃ :=
  let I := InjectiveResolution.of S.X₃
  (extendedResolution hS I).isoRightDerivedObj G (n+2) ≪≫
    HomologicalComplex.homologyIsoSc' _ (n+1) (n+2) (n+3) (by simp) (by simp) ≪≫
    (HomologicalComplex.homologyIsoSc' ((G.mapHomologicalComplex _).obj I.cocomplex) n (n+1) (n+2)
      (by simp) (by simp)).symm ≪≫ (I.isoRightDerivedObj G (n+1)).symm

end DimensionGrowth.EtaleBrauerLeray
