/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityGeometricRootsOfUnity
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.AffineEtaleModuleSections

/-! On a scheme over an algebraically closed field the constant group of
prime-to-characteristic roots identifies with the actual étale Kummer sheaf. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections AffineEtaleStalk
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] {S : Scheme.{0}} (f : S ⟶ Spec (.of K)) (m : ℕ)
local notation "Ab" => AddCommGrpCat.{0}
local notation "A" => AddCommGrpCat.of (Additive (rootsOfUnity m K))
local notation "C" => (Functor.const S.Etaleᵒᵖ).obj (A)

/-- Pull a ground-field root back along the structure map of each étale test scheme. -/
def constantRootsToEtale : C ⟶ (etaleRoots S m).obj where
  app V := AddCommGrpCat.ofHom (restrictRootsOfUnity (functionsOfMap (V.unop.hom ≫ f)) m).toAdditive
  naturality {U V} g := by
    apply AddCommGrpCat.ext
    intro a
    refine Eq.trans ?_ (Scheme.mu_map_apply S m ((Scheme.Etale.forget S).map g.unop) _).symm
    apply rootsOfUnity.coe_injective
    change functionsOfMap (V.unop.hom ≫ f) a.toMul.val.val =
      g.unop.left.appTop (functionsOfMap (U.unop.hom ≫ f) a.toMul.val.val)
    have w : g.unop.left ≫ U.unop.hom = V.unop.hom := by simpa using g.unop.w
    rw [← w,Category.assoc,functionsOfMap_pre]
    rfl

variable [IsAlgClosed K] (pos : 0 < m) (unit : (m : K) ≠ 0)

include pos unit in
theorem constantRootsToEtale_locallyBijective : S.smallEtaleTopology.W (constantRootsToEtale f m) := by
  apply (S.smallEtaleTopology.W_iff_isLocallyBijective _).mpr
  constructor
  · constructor
    intro V a b eq
    apply (covering_iff _).mpr
    intro x
    let g := (V.unop.left.presheaf.germ ⊤ x trivial).hom
    let h := g.comp (functionsOfMap (V.unop.hom ≫ f))
    have hv := congrArg (fun z : Additive (rootsOfUnity m Γ(V.unop.left,⊤)) ↦ g z.toMul.val.val) eq
    have ab : a = b := rootsOfUnity.coe_injective (h.injective hv)
    subst b
    exact ⟨_,𝟙 _,x,rfl,rfl⟩
  · constructor
    intro U a
    change Additive (rootsOfUnity m Γ(U.left,⊤)) at a
    apply (covering_iff _).mpr
    intro x
    let g := (U.left.presheaf.germ ⊤ x trivial).hom
    let h := functionsOfMap (U.hom ≫ f)
    obtain ⟨b,hb⟩ := (rootsOfUnity_local_bijective (g.comp h) m pos unit).surjective
      (restrictRootsOfUnity g m a.toMul)
    have eq : g (h b.val.val) = g a.toMul.val.val := congrArg (fun z : rootsOfUnity m _ ↦ z.val.val) hb
    obtain ⟨V,hx,i,i',e⟩ := U.left.presheaf.germ_eq x trivial trivial _ _ eq
    have same : i = i' := Subsingleton.elim _ _
    subst i'
    let W : U.left.Opens := V
    have res : W.ι.appTop = U.left.presheaf.map i.op ≫ W.topIso.inv := by
      rw [AlgebraicGeometry.Scheme.Opens.ι_appTop]
      change U.left.presheaf.map _ = U.left.presheaf.map i.op ≫ U.left.presheaf.map _
      rw [← Functor.map_comp]
      exact congrArg U.left.presheaf.map (Subsingleton.elim _ _)
    have restrict : W.ι.appTop (h b.val.val) = W.ι.appTop a.toMul.val.val := by
      rw [res]
      exact congrArg W.topIso.inv e
    let V' := Scheme.Etale.mk (W.ι ≫ U.hom)
    let q : V' ⟶ U := MorphismProperty.Over.homMk W.ι rfl
    refine ⟨V',q,⟨x,hx⟩,⟨Additive.ofMul b,?_⟩,rfl⟩
    refine Eq.trans ?_ (Scheme.mu_map_apply S m ((Scheme.Etale.forget S).map q) a).symm
    apply rootsOfUnity.coe_injective
    change functionsOfMap ((W.ι ≫ U.hom) ≫ f) b.val.val = W.ι.appTop a.toMul.val.val
    rw [Category.assoc,functionsOfMap_pre]
    exact restrict

/-- The coefficient identification uses the full group of geometric roots, with
no choice of a primitive root. -/
def geometricRootsConstantIso :
    (constantSheaf S.smallEtaleTopology Ab).obj (A) ≅ etaleRoots S m :=
  letI := (GrothendieckTopology.W_iff _ _).mp (constantRootsToEtale_locallyBijective f m pos unit)
  asIso ((presheafToSheaf S.smallEtaleTopology Ab).map (constantRootsToEtale f m)) ≪≫
    asIso ((sheafificationAdjunction S.smallEtaleTopology Ab).counit.app (etaleRoots S m))

end DimensionGrowth.EndpointOrthogonality
