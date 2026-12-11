/-
Parts of the degree-zero gluing argument are adapted from TauCeti,
CategoryTheory/Sites/SheafCohomology/Cech/DegreeZero.lean.
Copyright (c) 2026 The Tau Ceti contributors. Apache 2.0.
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Exact
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.DegreeZero
public import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
/-! Lifting a quotient section using degree-one Čech exactness. The proof
adjusts a family of local lifts by a zero-cochain in the kernel and then
uses the sheaf condition to glue them. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex TauCeti.CategoryTheory
namespace DimensionGrowth.EtaleCech
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type*} [Category.{0} C] [HasFiniteProducts C] {J : GrothendieckTopology C}
  {R : Type} [CommRing R] {α : Type} (U : α → C) {T : C} (t : IsTerminal T)
  {F G : Sheaf J (ModuleCat.{0} R)} (v : F ⟶ G)
theorem cechZero_lift_local (z : G.obj.obj (op T))
    (b : ∀ i, F.obj.obj (op (U i)))
    (hb : ∀ i, v.hom.app (op (U i)) (b i) = G.obj.map (t.from (U i)).op z) :
    ∃ c : ((cechComplexFunctor U).obj F.obj).X 0,
      ((cechComplexFunctor U).map v.hom).f 0 c = cechAugmentation₀ U t G.obj z := by
  let V (a : Fin 1 → α) := ∏ᶜ fun j ↦ U (a j)
  let p (a : Fin 1 → α) : V a ⟶ U (a 0) := Pi.π _ 0
  let b' (a : Fin 1 → α) := F.obj.map (p a).op (b (a 0))
  let factors (a : Fin 1 → α) := F.obj.obj (op (V a))
  let c := (ModuleCat.piIsoPi factors).inv b'
  refine ⟨c,?_⟩
  apply Concrete.limit_ext
  rintro ⟨a⟩
  have hπ := ConcreteCategory.congr_hom (cechComplexFunctor_map_f_π U F.obj v.hom 0 a) c
  have ha := ConcreteCategory.congr_hom (cechAugmentation₀_comp_π U t G.obj a) z
  have hval : Pi.π factors a c = b' a :=
    ConcreteCategory.congr_hom (ModuleCat.piIsoPi_inv_kernel_ι factors a) b'
  refine hπ.trans ((congrArg (v.hom.app (op (V a))) hval).trans (Eq.trans ?_ ha.symm))
  change v.hom.app _ (F.obj.map _ (b (a 0))) = G.obj.map (t.from (V a)).op z
  rw [v.hom.naturality_apply,hb,← Functor.map_comp_apply,← op_comp,t.hom_ext (p a ≫ t.from _) (t.from _)]

variable [HasSheafify J (ModuleCat.{0} R)]
  (S : ShortComplex (Sheaf J (ModuleCat.{0} R))) (hs : S.ShortExact)
include hs in
theorem lift_of_cechExact_one (cov : J.CoversTop U)
    (hex : ((cechComplexFunctor U).obj S.X₁.obj).ExactAt 1)
    (z : S.X₃.obj.obj (op T)) (b : ∀ i, S.X₂.obj.obj (op (U i)))
    (hb : ∀ i, S.g.hom.app (op (U i)) (b i) = S.X₃.obj.map (t.from (U i)).op z) :
    ∃ x, S.g.hom.app (op T) x = z := by
  let A := ModuleCat.{0} R
  let E (n : ℕ) := sheafToPresheaf J A ⋙ cechComplexFunctor U ⋙ HomologicalComplex.eval A (ComplexShape.up ℕ) n
  let CF := (cechComplexFunctor U).obj S.X₁.obj
  let CG := (cechComplexFunctor U).obj S.X₂.obj
  let CH := (cechComplexFunctor U).obj S.X₃.obj
  let φ := (cechComplexFunctor U).map S.f.hom
  let ψ := (cechComplexFunctor U).map S.g.hom
  obtain ⟨c,hc⟩ := cechZero_lift_local U t S.g z b hb
  have : Mono S.f := hs.mono_f
  have hmiddle : (S.map (E 1)).Exact := hs.exact.map_of_mono_of_preservesKernel (E 1) inferInstance inferInstance
  have hc0 : ψ.f 1 (CG.d 0 1 c) = 0 := by
    rw [← ψ.comm_apply 0 1,show ψ.f 0 c = _ from hc]
    exact ConcreteCategory.congr_hom (cechAugmentation₀_comp_d U t S.X₃.obj) z
  obtain ⟨w,hw⟩ := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hmiddle _ |>.mp hc0
  change φ.f 1 w = CG.d 0 1 c at hw
  have mon : Mono (φ.f 2) := (E 2).map_mono (f := S.f)
  have hw' : CF.d 1 2 w = 0 := by
    apply (ModuleCat.mono_iff_injective (φ.f 2)).mp mon
    rw [map_zero,← φ.comm_apply 1 2,hw]
    exact ConcreteCategory.congr_hom (CG.d_comp_d 0 1 2) c
  have hshort := (HomologicalComplex.exactAt_iff' CF 0 1 2 (by simp) (by simp)).mp hex
  obtain ⟨w₀,hw₀⟩ := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hshort w |>.mp hw'
  change CF.d 0 1 w₀ = w at hw₀
  have hc' : CG.d 0 1 (c - φ.f 0 w₀) = 0 := by rw [map_sub,φ.comm_apply 0 1,hw₀,hw,sub_self]
  obtain ⟨lg⟩ := (quasiIsoAt_cechAugmentation_zero_iff_isLimit U t S.X₂.obj).mp
    (quasiIsoAt_cechAugmentation_zero_of_coversTop U t cov S.X₂)
  let ker := ShortComplex.mk _ _ (cechAugmentation₀_comp_d U t S.X₂.obj)
  obtain ⟨x,hx⟩ := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact ker).mp (ker.exact_of_f_is_kernel lg) _ |>.mp hc'
  change cechAugmentation₀ U t S.X₂.obj x = c - φ.f 0 w₀ at hx
  obtain ⟨lh⟩ := (quasiIsoAt_cechAugmentation_zero_iff_isLimit U t S.X₃.obj).mp
    (quasiIsoAt_cechAugmentation_zero_of_coversTop U t cov S.X₃)
  have hm : Mono (cechAugmentation₀ U t S.X₃.obj) := mono_of_isLimit_fork lh
  refine ⟨x,(ModuleCat.mono_iff_injective _).mp hm ?_⟩
  have nat := ConcreteCategory.congr_hom (augmentation₀_naturality U t _ S.g.hom) x
  have zer : ψ.f 0 (φ.f 0 w₀) = 0 := ConcreteCategory.congr_hom (S.map (E 0)).zero w₀
  change ψ.f 0 (cechAugmentation₀ U t S.X₂.obj x) = cechAugmentation₀ U t S.X₃.obj (S.g.hom.app (op T) x) at nat
  rw [← nat,hx,map_sub,zer,sub_zero]
  exact hc
end DimensionGrowth.EtaleCech
