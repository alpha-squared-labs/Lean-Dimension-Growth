/-
Copyright (c) 2026 The Tau Ceti contributors. Released under Apache 2.0.
The low-degree arguments below are adapted from
TauCeti.CategoryTheory.Sites.SheafCohomology.Leray.Edge at 76161b5b.
-/
module

public import Mathlib.CategoryTheory.Abelian.Exact
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback

/-! The degree-two Leray injection via exactness of direct image on the
first injective embedding. The comparison uses cohomology pullback
followed by the adjunction counit. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits CategoryTheory.Sheaf
open CategoryTheory.Sheaf.H AddCommGrpCat
universe w w₁ w₂
namespace DimensionGrowth.EtaleBrauerLeray
variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  {D : Type*} [Category* D] {K : GrothendieckTopology D}
  [HasSheafify J AddCommGrpCat.{w}]

/-- A right adjoint whose left adjoint preserves monomorphisms sends injective sheaves to
sheaves with vanishing higher cohomology (Stacks, Lemma 21.14.1 (072Z)). -/
lemma subsingleton_H_succ_obj_of_injective [HasExt.{w₁} (Sheaf J AddCommGrpCat.{w})]
    {pb : Sheaf J AddCommGrpCat.{w} ⥤ Sheaf K AddCommGrpCat.{w}}
    {pf : Sheaf K AddCommGrpCat.{w} ⥤ Sheaf J AddCommGrpCat.{w}} (adj : pb ⊣ pf)
    [pb.PreservesMonomorphisms] (I : Sheaf K AddCommGrpCat.{w}) [Injective I] (n : ℕ) :
    Subsingleton (H (pf.obj I) (n + 1)) :=
  have := adj.map_injective I (inferInstance : Injective I)
  inferInstance

variable [HasSheafify K AddCommGrpCat.{w}]
  [HasExt.{w₁} (Sheaf J AddCommGrpCat.{w})] [HasExt.{w₂} (Sheaf K AddCommGrpCat.{w})]

variable {pb : Sheaf J AddCommGrpCat.{w} ⥤ Sheaf K AddCommGrpCat.{w}} [pb.Additive]
  [PreservesFiniteLimits pb] [PreservesFiniteColimits pb]
  {pf : Sheaf K AddCommGrpCat.{w} ⥤ Sheaf J AddCommGrpCat.{w}} (adj : pb ⊣ pf)
  (c : (constantSheaf K AddCommGrpCat.{w}).obj (of (ULift ℤ)) ⟶
    pb.obj ((constantSheaf J AddCommGrpCat.{w}).obj (of (ULift ℤ))))

/-- The edge map `Hⁿ(C, f_* F) →+ Hⁿ(D, F)` of the Leray spectral sequence, for an exact functor
`pb` with right adjoint `pf` and a comparison `c : ℤ_K ⟶ pb ℤ_J` of constant sheaves: the
pullback of cohomology to `Hⁿ(D, pb (pf F))` followed by the map induced by the counit
`pb (pf F) ⟶ F`. -/
def lerayEdge (F : Sheaf K AddCommGrpCat.{w}) (n : ℕ) : H (pf.obj F) n →+ H F n :=
  (H.map (adj.counit.app F) n).comp (Sheaf.H.pullback pb c (pf.obj F) n)

/-- The edge map is pullback followed by the map induced by the counit. -/
lemma lerayEdge_apply {F : Sheaf K AddCommGrpCat.{w}} {n : ℕ} (x : H (pf.obj F) n) :
    lerayEdge adj c F n x = H.map (adj.counit.app F) n (Sheaf.H.pullback pb c (pf.obj F) n x) := (rfl)

/-- The edge map is natural in the coefficient sheaf. -/
lemma lerayEdge_naturality {F₁ F₂ : Sheaf K AddCommGrpCat.{w}} (φ : F₁ ⟶ F₂) {n : ℕ}
    (x : H (pf.obj F₁) n) :
    lerayEdge adj c F₂ n (H.map (pf.map φ) n x) = H.map φ n (lerayEdge adj c F₁ n x) := by
  simp only [lerayEdge_apply, pullback_naturality, ← H.map_comp_apply]
  rw [adj.counit_naturality φ]

/-- The edge map commutes with the connecting homomorphisms of a short exact sequence `S` of
abelian sheaves on `(D, K)` whose pushforward `pf S` is short exact. -/
lemma lerayEdge_δ [pf.PreservesZeroMorphisms] {S : ShortComplex (Sheaf K AddCommGrpCat.{w})}
    (hS : S.ShortExact) (hS' : (S.map pf).ShortExact) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
    (x : H (pf.obj S.X₃) n₀) :
    lerayEdge adj c S.X₁ n₁ (H.δ hS' n₀ n₁ h x) =
      H.δ hS n₀ n₁ h (lerayEdge adj c S.X₃ n₀ x) := by
  let φ : (S.map pf).map pb ⟶ S :=
    { τ₁ := adj.counit.app S.X₁
      τ₂ := adj.counit.app S.X₂
      τ₃ := adj.counit.app S.X₃ }
  exact Sheaf.H.map_pullback_δ pb c hS' hS φ n₀ n₁ h x


/-- In degree zero, the edge map sends the class of a map `g : ℤ_J ⟶ f_* F` to its adjoint
`ℤ_K ⟶ pb ℤ_J ⟶ F`, precomposed with `c`. -/
@[simp]
lemma addEquiv₀_lerayEdge {F : Sheaf K AddCommGrpCat.{w}} (x : H (pf.obj F) 0) :
    Ext.addEquiv₀ (lerayEdge adj c F 0 x) = c ≫ (adj.homEquiv _ _).symm (Ext.addEquiv₀ x) := by
  simp [lerayEdge_apply, H.addEquiv₀_map, Adjunction.homEquiv_counit]

/-- When the comparison `c` of constant sheaves is an isomorphism, as it is for a morphism of
sites, the edge map is bijective in degree zero: both sides are the global sections of `F`. -/
lemma lerayEdge_zero_bijective [IsIso c] (F : Sheaf K AddCommGrpCat.{w}) :
    Function.Bijective (lerayEdge adj c F 0) := by
  rw [← (Ext.addEquiv₀ (X := (constantSheaf K AddCommGrpCat.{w}).obj (of (ULift ℤ)))
    (Y := F)).bijective.of_comp_iff']
  have h : ⇑Ext.addEquiv₀ ∘ ⇑(lerayEdge adj c F 0) =
      (c ≫ ·) ∘ (adj.homEquiv _ _).symm ∘ Ext.addEquiv₀ :=
    funext (addEquiv₀_lerayEdge adj c)
  exact h ▸ ((asIso c).homFromEquiv.symm.bijective.comp
    ((adj.homEquiv _ _).symm.bijective.comp Ext.addEquiv₀.bijective))

/-- For a short exact sequence `0 ⟶ F ⟶ I ⟶ Q ⟶ 0` of abelian sheaves on `(D, K)` and a left exact
`f_*`, the edge map on a class `δ v`, for the short exact sequence
`0 ⟶ f_* F ⟶ f_* I ⟶ f_* I / f_* F ⟶ 0`, is `δ` of the edge map on the image of
`v` in the cohomology of `f_* Q`. -/
lemma lerayEdge_δ_cokernelSequence [pf.Additive] [PreservesFiniteLimits pf]
    {S : ShortComplex (Sheaf K AddCommGrpCat.{w})} (hS : S.ShortExact)
    (n : ℕ) (v : H (cokernel (pf.map S.f)) n) :
    lerayEdge adj c S.X₁ (n + 1)
        (H.δ (have := hS.mono_f; TauCeti.cokernelSequence_shortExact (pf.map S.f))
          n (n + 1) rfl v) =
      H.δ hS n (n + 1) rfl (lerayEdge adj c S.X₃ n (H.map (pf.cokernelMapFToMapX₃ S) n v)) := by
  have := hS.mono_f
  let φ : (ShortComplex.mk (pf.map S.f) (cokernel.π (pf.map S.f))
      (cokernel.condition _)).map pb ⟶ S :=
    { τ₁ := adj.counit.app S.X₁
      τ₂ := adj.counit.app S.X₂
      τ₃ := pb.map (pf.cokernelMapFToMapX₃ S) ≫ adj.counit.app S.X₃
      comm₁₂ := (adj.counit.naturality S.f).symm
      comm₂₃ := by
        dsimp only [ShortComplex.map_g]
        rw [← pb.map_comp_assoc, Functor.π_cokernelMapFToMapX₃]
        exact (adj.counit.naturality S.g).symm }
  -- The edge map is `H.map (counit) ∘ pullback` by definition.
  rw [lerayEdge_apply adj c (F := S.X₃), pullback_naturality, ← H.map_comp_apply]
  exact Sheaf.H.map_pullback_δ pb c (TauCeti.cokernelSequence_shortExact (pf.map S.f)) hS φ n (n + 1) rfl v

/-- When the comparison `c` of constant sheaves is an isomorphism, the edge map is injective in
degree one: `H¹(C, f_* F) ⟶ H¹(D, F)` is the first map of the five-term exact sequence of the
Leray spectral sequence (Stacks, Lemma 21.14.5 (0732)). -/
lemma lerayEdge_one_injective [IsIso c] [EnoughInjectives (Sheaf K AddCommGrpCat.{w})]
    (F : Sheaf K AddCommGrpCat.{w}) : Function.Injective (lerayEdge adj c F 1) := by
  have := adj.rightAdjoint_preservesLimits
  have : pf.Additive := pf.additive_of_preserves_binary_products
  let ι := Injective.ι F
  let S := ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
  have hS : S.ShortExact := TauCeti.cokernelSequence_shortExact ι
  have hT := TauCeti.cokernelSequence_shortExact (pf.map S.f)
  have : Mono (pf.cokernelMapFToMapX₃ S) := (pf.shortExact_cokernelMapFToMapX₃ hS).mono_f
  -- Since `f_* I` is injective, every degree-one class is `δ v` for a section `v` of
  -- `f_* I / f_* F`.
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  have := subsingleton_H_succ_obj_of_injective adj (Injective.under F) 0
  obtain ⟨v, rfl⟩ := δ_surjective hT 0 1 rfl this x
  rw [lerayEdge_δ_cokernelSequence adj c hS 0 v] at hx
  -- The image of `v` in `H⁰(D, Q)` lifts to `H⁰(D, I) ≅ H⁰(C, f_* I)`, so `v` comes from `f_* I`.
  obtain ⟨z, hz⟩ := (exact_map_δ hS 0 1 rfl _).1 hx
  obtain ⟨z, rfl⟩ := (lerayEdge_zero_bijective adj c _).2 z
  rw [← lerayEdge_naturality] at hz
  obtain rfl : v = H.map (cokernel.π (pf.map S.f)) 0 z :=
    H.map_injective (pf.cokernelMapFToMapX₃ S) (by
      rw [← H.map_comp_apply, Functor.π_cokernelMapFToMapX₃]
      exact ((lerayEdge_zero_bijective adj c _).1 hz).symm)
  exact (exact_map_δ hT 0 1 rfl).apply_apply_eq_zero z

/-- Dimension shifting for the edge map, injectivity: for a short exact sequence
`0 ⟶ F ⟶ I ⟶ Q ⟶ 0` with `I` injective whose pushforward is short exact, if the edge map of `I`
is surjective and that of `Q` injective in degree `n`, the edge map of `F` is injective in degree
`n + 1`, as `Hⁿ⁺¹(C, f_* I) = 0`. -/
lemma lerayEdge_succ_injective [pf.PreservesZeroMorphisms]
    {S : ShortComplex (Sheaf K AddCommGrpCat.{w})} (hS : S.ShortExact) (hT : (S.map pf).ShortExact)
    [Injective S.X₂] {n : ℕ} (hI : Function.Surjective (lerayEdge adj c S.X₂ n))
    (hQ : Function.Injective (lerayEdge adj c S.X₃ n)) :
    Function.Injective (lerayEdge adj c S.X₁ (n + 1)) := by
  have := subsingleton_H_succ_obj_of_injective adj S.X₂ n
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := longSequence_exact₁ hT x
    (Subsingleton.elim (α := H (pf.obj S.X₂) (n + 1)) _ _) rfl
  rw [lerayEdge_δ adj c hS hT] at hx
  obtain ⟨z, hz⟩ := longSequence_exact₃ hS _ rfl hx
  obtain ⟨z, rfl⟩ := hI z
  obtain rfl : H.map (pf.map S.g) n z = y := hQ ((lerayEdge_naturality adj c _ z).trans hz)
  exact congr($((longSequence_exact hT n (n + 1) rfl).zero 1) z)

/-- An epimorphism after pushing the first injective presentation suffices
for the edge injection in degree two. -/
theorem lerayEdge_two_injective [IsIso c] [EnoughInjectives (Sheaf K AddCommGrpCat.{w})]
    (F : Sheaf K AddCommGrpCat.{w})
    (onto : Epi (pf.map (cokernel.π (Injective.ι F)))) :
    Function.Injective (lerayEdge adj c F 2) := by
  have := adj.rightAdjoint_preservesLimits
  have : pf.Additive := pf.additive_of_preserves_binary_products
  let S := ShortComplex.cokernelSequence (Injective.ι F)
  have hS : S.ShortExact := TauCeti.cokernelSequence_shortExact _
  have : Mono S.f := hS.mono_f
  have hT : (S.map pf).ShortExact :=
    { exact := hS.exact.map_of_mono_of_preservesKernel pf inferInstance inferInstance
      mono_f := inferInstanceAs (Mono (pf.map S.f))
      epi_g := onto }
  have : Injective S.X₂ := inferInstanceAs (Injective (Injective.under F))
  apply lerayEdge_succ_injective adj c hS hT _ (lerayEdge_one_injective adj c S.X₃)
  intro z
  exact ⟨0,Subsingleton.elim _ _⟩

end DimensionGrowth.EtaleBrauerLeray
