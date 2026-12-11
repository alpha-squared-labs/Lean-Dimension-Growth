/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierBinaryKummerCoefficients

/-! Arbitrary changes of coefficients on the integral quadratic sign.
On each representable test the alternating image of an involutive
permutation has a split inclusion, even when two is a zero divisor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Fourier
open BettiPhaseGraph KummerSign EtaleLinearHom
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Choosing one element of each orbit of size two splits the alternating
image over any coefficient ring. Fixed points contribute zero. -/
theorem freeInvolution_innerInverse (R : Type) [CommRing R] {X : Type} (f : X ⟶ X)
    (inv : f ≫ f = 𝟙 X) :
    let N := 𝟙 ((ModuleCat.free R).obj X) - (ModuleCat.free R).map f
    ∃ d : (ModuleCat.free R).obj X ⟶ (ModuleCat.free R).obj X,N ≫ d ≫ N = N := by
  classical
  let : LinearOrder X := linearOrderOfSTO WellOrderingRel
  let S := (ModuleCat.free R).obj X
  let N := 𝟙 S - (ModuleCat.free R).map f
  let gen (x : X) : S := ModuleCat.freeMk x
  let d : S ⟶ S := ModuleCat.freeDesc (↾fun x : X ↦ if x < f x then gen x else 0)
  have dn (x : X) : d (gen x) = if x < f x then gen x else 0 := ModuleCat.freeDesc_apply _ x
  have nn (x : X) : N (gen x) = gen x - gen (f x) := by
    change gen x - (ModuleCat.free R).map f (ModuleCat.freeMk x) = _
    rw [ModuleCat.free_map_apply]
  refine ⟨d,ModuleCat.free_hom_ext (fun x ↦ ?_)⟩
  change N (d (N (gen x))) = N (gen x)
  have fx : f (f x) = x := ConcreteCategory.congr_hom inv x
  rw [nn,map_sub,dn,dn,fx]
  rcases lt_trichotomy x (f x) with lt|eq|gt
  · simp [lt,not_lt.mpr lt.le,nn]
  · simp [← eq]
  · simp [gt,not_lt.mpr gt.le,nn,fx]

variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A] (ρ : R →+* S)
  (u : A) (et : Algebra.Etale A (Cover u))
local notation "site" => Spec (.of A)
local notation "E" => ModuleCat.extendScalars.{0,0,0} ρ
local notation "W" => (Functor.whiskeringRight (site).Etaleᵒᵖ _ _).obj (E)
local notation "N" => signNorm u et R

/-- The map from the scalar-extended alternating image into the permutation
presheaf is still injective, including for nonflat coefficient quotients. -/
theorem signNorm_mono_afterCoefficients : Mono ((W).map (image.ι (N))) := by
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro U
  let V := (evaluation _ (ModuleCat.{0} R)).obj U
  let τ := ((shrinkYoneda.{0}).map (deck u et)).app U
  have sq : τ ≫ τ = 𝟙 _ := by
    let T := shrinkYoneda.{0} ⋙ (evaluation _ (Type 0)).obj U
    exact (T.map_comp _ _).symm.trans ((T.congr_map (deck_square u et)).trans (T.map_id _))
  obtain ⟨d,rel⟩ := freeInvolution_innerInverse R τ sq
  change V.map (N) ≫ d ≫ V.map (N) = V.map (N) at rel
  let m := V.map (image.ι (N))
  let e := V.map (factorThruImage (N))
  have fac : e ≫ m = V.map (N) := (V.map_comp ..).symm.trans (V.congr_map (image.fac (N)))
  have retract : m ≫ (d ≫ e) = 𝟙 _ := by
    apply (cancel_epi e).mp
    apply (cancel_mono m).mp
    simpa only [Category.assoc,fac,Category.comp_id] using
      (show e ≫ m ≫ d ≫ e ≫ m = e ≫ m by simpa only [← Category.assoc,fac] using rel)
  change Mono ((E).map m)
  have : IsSplitMono m := ⟨⟨d ≫ e,retract⟩⟩
  infer_instance

/-- The integral Kummer sign reduces to the native sign over the target
coefficient ring for every ring homomorphism. -/
def kummerSign_arbitraryCoefficients :
    (extendCoeff (site) ρ).obj (signSheaf u et R) ≅ signSheaf u et S := by
  have mono := signNorm_mono_afterCoefficients ρ u et
  let a := image.isoStrongEpiMono ((W).map (factorThruImage (N))) ((W).map (image.ι (N)))
    ((W).map_comp .. |>.symm.trans ((W).congr_map (image.fac (N))))
  let e := (extendFreeSectionsIso (A:=A) ρ).app (siteObject u et)
  have nat := (extendFreeSectionsIso (A:=A) ρ).hom.naturality (deck u et)
  have eq : e.hom ≫ signNorm u et S = (W).map (N) ≫ e.hom := by
    change e.hom ≫ (𝟙 _ - _) = (W).map (𝟙 _ - _) ≫ e.hom
    rw [Functor.map_sub,(W).map_id,Preadditive.comp_sub,Preadditive.sub_comp,Category.id_comp,Category.comp_id]
    exact congrArg (_ - ·) nat.symm
  exact extendSheafification ρ _ ≪≫ (presheafToSheaf (site).smallEtaleTopology (ModuleCat.{0} S)).mapIso
    (a ≪≫ (im (C := (site).Etaleᵒᵖ ⥤ ModuleCat.{0} S)).mapIso (Arrow.isoMk' _ _ e e eq))

end DimensionGrowth.Fourier
