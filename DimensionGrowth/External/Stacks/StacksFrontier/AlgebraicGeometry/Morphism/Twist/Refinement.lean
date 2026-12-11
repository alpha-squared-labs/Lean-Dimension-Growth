/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.GluedTwistAlgebra.Assemble
public import StacksFrontier.AlgebraicGeometry.ModuleHomGlue.Restrict
public import StacksFrontier.AlgebraicGeometry.Morphism.ChartPullback
public import StacksFrontier.AlgebraicGeometry.ProjTwistCompTwistMap.Comp
public import StacksFrontier.AlgebraicGeometry.TwistLocality.Basic
import StacksFrontier.AlgebraicGeometry.ModuleHomGlue.Pullback
public import StacksFrontier.AlgebraicGeometry.Morphism.Twist.Compatibility

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.AlgebraicGeometry.ProjShared
open Stacks.AlgebraicGeometry.ProjTwistChain
open Stacks.AlgebraicGeometry.ProjTwistCompare
open Stacks.AlgebraicGeometry.RelativeProj
open Stacks.AlgebraicGeometry.RelativeProjBridge
open Stacks.AlgebraicGeometry.RelativeProjTwists
open Stacks.AlgebraicGeometry.RelativeProjMapDomain
open Stacks.AlgebraicGeometry.Tag07ZGMorphism

namespace Stacks.AlgebraicGeometry.Tag07ZGTwist


universe u

variable {S : Scheme.{u}} {A B : SheafGradedAlgebra S}

variable (ψ : SheafGradedAlgebraHom A B)

/-! ### The comparison maps over a nested pair of affine opens of the base -/

section Nested

attribute [local implicit_reducible] AlgebraicGeometry.Proj

variable (ψ : SheafGradedAlgebraHom A B) (T U : S.Opens) (h : T ≤ U)
  (hT : IsAffineOpen T) (hU : IsAffineOpen U) (n : ℤ)

/-- **The comparison maps of Tag 01MY over a nested pair of affine opens of the base are
compatible with Tag 01NO's comparisons.** For affine opens `T ⊆ U` of the base, the comparison
map of Tag 01MY for the induced homomorphism `Γ(U, A) ⟶ Γ(U, B)`, pulled back along the
transition `U(ψ_T) ⟶ U(ψ_U)` of the chart domains, followed by the comparison map of the
restriction `Γ(U, B) ⟶ Γ(T, B)`, is the comparison map of the restriction
`Γ(U, A) ⟶ Γ(T, A)` followed by the comparison map of Tag 01MY for `Γ(T, A) ⟶ Γ(T, B)`.

Both sides are the comparison map of the single graded ring homomorphism `Γ(U, A) ⟶ Γ(T, B)`,
read through the two factorizations that
`Stacks.AlgebraicGeometry.RelativeProjMapDomain.SheafGradedAlgebraHom.res_comp_sectionHom`
equates: the composition law is Tag 01MZ's third assertion in the form `twistMapAt_comp`, and the
passage between the two factorizations is `twistMapAt_congr`.

The two morphisms `p` and `j` identifying `Proj Γ(T, A)` and `Proj Γ(T, B)` with the domains of
definition of the two restrictions, which are everything by Tag 01NO, are arguments pinned by
their two defining equations rather than written out: `U(ψ_T)` has nine occurrences inside the
factors and expanding them exceeds the kernel's budget. -/
public theorem twistMapAt_nested
    (p : (mapDomain (A.grading T) (B.grading T) (ψ.sectionHom T)).toScheme ⟶
      (mapDomain (A.grading U) (A.grading T) (A.res h)).toScheme)
    (hpd : p ≫ mapHom (A.grading U) (A.grading T) (A.res h) =
      mapHom (A.grading T) (B.grading T) (ψ.sectionHom T) ≫ projInclusionMap A T U h hT hU)
    (hpm : p ≫ (mapDomain (A.grading U) (A.grading T) (A.res h)).ι =
      mapHom (A.grading T) (B.grading T) (ψ.sectionHom T))
    (j : (mapDomain (A.grading T) (B.grading T) (ψ.sectionHom T)).toScheme ⟶
      (mapDomain (B.grading U) (B.grading T) (B.res h)).toScheme)
    (hjm : j ≫ mapHom (B.grading U) (B.grading T) (B.res h) =
      (mapDomain (A.grading T) (B.grading T) (ψ.sectionHom T)).ι ≫
        projInclusionMap B T U h hT hU)
    (hji : j ≫ (mapDomain (B.grading U) (B.grading T) (B.res h)).ι =
      (mapDomain (A.grading T) (B.grading T) (ψ.sectionHom T)).ι) :
    twistMapAt (A.grading U) (A.grading T) (A.res h) n p hpd hpm ≫
        twistMapAt (A.grading T) (B.grading T) (ψ.sectionHom T) n
          (𝟙 (mapDomain (A.grading T) (B.grading T) (ψ.sectionHom T)).toScheme)
          (Category.id_comp _) (Category.id_comp _) =
      twistMapAt (A.grading U) (B.grading U) (ψ.sectionHom U) n
          (chartDomainTrans ψ T U h hT hU) (chartDomainTrans_comp_mapHom ψ T U h hT hU)
          (chartDomainTrans_ι ψ T U h hT hU) ≫
        twistMapAt (B.grading U) (B.grading T) (B.res h) n j hjm hji := by
  have hd₁ : ((AlgebraicGeometry.Proj (B.grading T)).isoOfEq
          (mapDomain_sectionHom_comp_res ψ T U h hT hU)).inv ≫
        mapHom (A.grading U) (B.grading T) ((ψ.sectionHom T).comp (A.res h)) =
      mapHom (A.grading T) (B.grading T) (ψ.sectionHom T) ≫ projInclusionMap A T U h hT hU := by
    rw [← isoOfEq_comp_mapHom_comp_projInclusionMap ψ T U h hT hU, Iso.inv_hom_id_assoc]
  have hi₁ : ((AlgebraicGeometry.Proj (B.grading T)).isoOfEq
          (mapDomain_sectionHom_comp_res ψ T U h hT hU)).inv ≫
        (mapDomain (A.grading U) (B.grading T) ((ψ.sectionHom T).comp (A.res h))).ι =
      (mapDomain (A.grading T) (B.grading T) (ψ.sectionHom T)).ι :=
    Scheme.isoOfEq_inv_ι _ (mapDomain_sectionHom_comp_res ψ T U h hT hU)
  have hd₂ : ((AlgebraicGeometry.Proj (B.grading T)).isoOfEq
          (mapDomain_res_comp_sectionHom ψ T U h hT hU)).inv ≫
        mapHom (A.grading U) (B.grading T) ((B.res h).comp (ψ.sectionHom U)) =
      mapHom (A.grading T) (B.grading T) (ψ.sectionHom T) ≫ projInclusionMap A T U h hT hU := by
    rw [← isoOfEq_comp_chartDomainTrans_comp_mapHom ψ T U h hT hU, Iso.inv_hom_id_assoc,
      chartDomainTrans_comp_mapHom]
  have hi₂ : ((AlgebraicGeometry.Proj (B.grading T)).isoOfEq
          (mapDomain_res_comp_sectionHom ψ T U h hT hU)).inv ≫
        (mapDomain (A.grading U) (B.grading T) ((B.res h).comp (ψ.sectionHom U))).ι =
      (mapDomain (A.grading T) (B.grading T) (ψ.sectionHom T)).ι :=
    Scheme.isoOfEq_inv_ι _ (mapDomain_res_comp_sectionHom ψ T U h hT hU)
  rw [← twistMapAt_comp (A.grading U) (A.grading T) (B.grading T) (A.res h) (ψ.sectionHom T) n
      _ p _ hd₁ hpd hpm (Category.id_comp _) hi₁ (Category.id_comp _),
    ← twistMapAt_comp (A.grading U) (B.grading U) (B.grading T) (ψ.sectionHom U) (B.res h) n
      _ (chartDomainTrans ψ T U h hT hU) j hd₂ (chartDomainTrans_comp_mapHom ψ T U h hT hU)
      (chartDomainTrans_ι ψ T U h hT hU) hjm hi₂ hji]
  exact twistMapAt_congr (A.grading U) (B.grading T) (ψ.res_comp_sectionHom h).symm n _ _
    hd₁ hi₁ hd₂ hi₂

end Nested

/-! ### Local data compatible on refinements glue -/

section Refine

open Stacks.AlgebraicGeometry.ModuleHomGlue

variable {Y : Scheme.{u}}

/-- **The compatibility hypothesis of
`Stacks.AlgebraicGeometry.ModuleHomGlue.existsUnique_hom_of_restrict_cover` follows from its
nested case**, for a cover whose pairwise overlaps are covered by members below both.

The hypothesis of that theorem is an equality of maps on the sections of the source over an open
of the base scheme seen by two members of the cover. Here that open is covered by the opens it
has in common with the members refining both, the target is a sheaf, and on each of those the two
maps are the map of the refining member, by the nested case. The passage from the open to the
smaller ones is `Stacks.AlgebraicGeometry.ModuleHomGlue.localApp_map`, and the separation is the
sheaf axiom for the target in the form
`TopCat.Sheaf.eq_of_locally_eq_of_isSheafPresheaf`.

**The nested case is taken with respect to an arbitrary relation `R` on the index, not with
respect to the containment of the images.** For the covering of `U(ψ)` by its pieces the two are
not the same: the piece over an affine open `T` of the base is `U(ψ) ⊓ p⁻¹(T)`, so one piece is
contained in another whenever `U(ψ)` does not meet the difference of the two affine opens, while
the agreement of the chart-local comparison maps is available only for a genuine inclusion
`T ⊆ U` of affine opens of the base. The containment of the images is nowhere used below, so `R`
is left free and the refinement supplies it. -/
public theorem localApp_eq_of_refine {ι : Type u} {Z : ι → Scheme.{u}}
    (g : ∀ i, Z i ⟶ Y) [∀ i, IsOpenImmersion (g i)] {M N : Y.Modules}
    (Θ : ∀ i, M.restrict (g i) ⟶ N.restrict (g i))
    {κ : ι → ι → Type u} (rf : ∀ i j, κ i j → ι) (R : ι → ι → Prop)
    (hrf₁ : ∀ (i j : ι) (k : κ i j), R i (rf i j k))
    (hrf₂ : ∀ (i j : ι) (k : κ i j), R j (rf i j k))
    (hcov : ∀ i j : ι, g i ''ᵁ (⊤ : (Z i).Opens) ⊓ g j ''ᵁ (⊤ : (Z j).Opens) ≤
      ⨆ k : κ i j, g (rf i j k) ''ᵁ (⊤ : (Z (rf i j k)).Opens))
    (hnest : ∀ (i j : ι), R i j →
      ∀ (V : Y.Opens) (W₁ : (Z i).Opens) (W₂ : (Z j).Opens)
        (h₁ : g i ''ᵁ W₁ = V) (h₂ : g j ''ᵁ W₂ = V),
        localApp (g i) (Θ i) h₁ = localApp (g j) (Θ j) h₂)
    (i j : ι) (W₁ : (Z i).Opens) (W₂ : (Z j).Opens) (V : Y.Opens)
    (h₁ : g i ''ᵁ W₁ = V) (h₂ : g j ''ᵁ W₂ = V) :
    localApp (g i) (Θ i) h₁ = localApp (g j) (Θ j) h₂ := by
  have hVi : V ≤ g i ''ᵁ (⊤ : (Z i).Opens) := h₁ ▸ Scheme.Hom.image_mono (g i) le_top
  have hVj : V ≤ g j ''ᵁ (⊤ : (Z j).Opens) := h₂ ▸ Scheme.Hom.image_mono (g j) le_top
  have hc : V ≤ ⨆ k : κ i j, V ⊓ g (rf i j k) ''ᵁ (⊤ : (Z (rf i j k)).Opens) := by
    rw [← inf_iSup_eq]
    exact le_inf le_rfl ((le_inf hVi hVj).trans (hcov i j))
  refine ConcreteCategory.hom_ext _ _ fun s => ?_
  refine TopCat.Sheaf.eq_of_locally_eq_of_isSheafPresheaf N.isSheaf
    (fun k : κ i j => V ⊓ g (rf i j k) ''ᵁ (⊤ : (Z (rf i j k)).Opens))
    (fun _ => inf_le_left) hc fun k => ?_
  have hk : V ⊓ g (rf i j k) ''ᵁ (⊤ : (Z (rf i j k)).Opens) ≤ V := inf_le_left
  have pi := image_preimage_eq_self (g i) (hk.trans hVi)
  have pj := image_preimage_eq_self (g j) (hk.trans hVj)
  have pr := image_preimage_eq_self (g (rf i j k)) (inf_le_right :
    V ⊓ g (rf i j k) ''ᵁ (⊤ : (Z (rf i j k)).Opens) ≤ _)
  refine Eq.trans (localApp_map (g i) (Θ i) h₁ pi hk s).symm (Eq.trans ?_
    (localApp_map (g j) (Θ j) h₂ pj hk s))
  refine Eq.trans (congrArg (fun φ => φ (M.presheaf.map (homOfLE hk).op s))
    (hnest i (rf i j k) (hrf₁ i j k) _ _ _ pi pr)) ?_
  exact congrArg (fun φ => φ (M.presheaf.map (homOfLE hk).op s))
    (hnest j (rf i j k) (hrf₂ i j k) _ _ _ pj pr).symm

end Refine

end Stacks.AlgebraicGeometry.Tag07ZGTwist

end
