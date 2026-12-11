/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Abelian.Exact

/-! A criterion for vanishing of the actual first right-derived functor
on an object whose extensions remain epimorphic after direct image. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EtaleBrauerLeray
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [EnoughInjectives C] (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]

/-- In degree one the cocycles in an injective resolution are the
quotient of its first term by the object being resolved. If this
quotient projection remains an epimorphism, the pushed resolution has
zero first cohomology. -/
theorem isZero_rightDerived_one_of_shortExact (F : C)
    (onto : ∀ {E Q : C} (i : F ⟶ E) (π : E ⟶ Q) (w : i ≫ π = 0),
      (ShortComplex.mk i π w).ShortExact → Epi (G.map π)) : IsZero ((G.rightDerived 1).obj F) := by
  let I := InjectiveResolution.of F
  let S := I.cocomplex.sc' 0 1 2
  have hS : S.Exact := I.exact_succ 0
  let i := I.ι.f 0
  have w : i ≫ S.toCycles = 0 := by
    rw [← cancel_mono S.iCycles, Category.assoc, S.toCycles_i, zero_comp]
    exact I.ι_f_zero_comp_complex_d
  let T := ShortComplex.mk i S.toCycles w
  let φ : T ⟶ ShortComplex.mk _ _ I.ι_f_zero_comp_complex_d :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := S.iCycles
      comm₂₃ := by rw [Category.id_comp]; exact S.toCycles_i.symm }
  have hT : T.ShortExact :=
    { exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr I.exact₀
      mono_f := inferInstanceAs (Mono (I.ι.f 0))
      epi_g := hS.epi_toCycles }
  have : Epi (G.map S.toCycles) := onto i _ w hT
  let A := ShortComplex.mk S.iCycles S.g S.iCycles_g
  have hA : A.Exact := ShortComplex.exact_of_f_is_kernel _ S.cyclesIsKernel
  have hAG := hA.map_of_mono_of_preservesKernel G (inferInstanceAs (Mono S.iCycles)) inferInstance
  let ψ : S.map G ⟶ A.map G :=
    { τ₁ := G.map S.toCycles
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by
        change G.map S.toCycles ≫ G.map S.iCycles = G.map S.f ≫ 𝟙 _
        rw [← G.map_comp, S.toCycles_i, Category.comp_id] }
  have hSG : (S.map G).Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).mpr hAG
  let K := (G.mapHomologicalComplex _).obj I.cocomplex
  have ex : K.ExactAt 1 := (HomologicalComplex.exactAt_iff' K 0 1 2 (by simp) (by simp [CochainComplex.next])).mpr hSG
  exact IsZero.of_iso ((K.exactAt_iff_isZero_homology 1).mp ex) (I.isoRightDerivedObj G 1)

end DimensionGrowth.EtaleBrauerLeray
