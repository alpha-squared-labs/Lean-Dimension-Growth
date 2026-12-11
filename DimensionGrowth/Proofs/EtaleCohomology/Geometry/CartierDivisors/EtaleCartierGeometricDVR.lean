/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierZariskiGerms
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierUnramifiedDVR
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! A geometric étale local ring above a Zariski DVR is again a DVR.
The same Zariski uniformizer generates the orders on all pointed étale
neighbourhoods. No strict henselization comparison is assumed. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} [IsIntegral X] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ X)
local notation "Φ" => Scheme.pointSmallEtale s
local notation "O" => etaleRingSections X

omit [IsSepClosed Ω] in
/-- A uniformizer at a point of an affine scheme can be chosen among global sections. -/
theorem etaleCartier_exists_affineUniformizer [IsAffine X] [IsDiscreteValuationRing (X.presheaf.stalk (s default))] :
    ∃ a : Γ(X,⊤), Irreducible (X.presheaf.germ ⊤ (s default) trivial a) := by
  let z : (⊤ : X.Opens) := ⟨s default,trivial⟩
  let R := X.presheaf.stalk (s default)
  let M := ((isAffineOpen_top X).primeIdealOf z).asIdeal.primeCompl
  let : Algebra Γ(X,⊤) R := TopCat.Presheaf.algebra_section_stalk X.presheaf z
  have : IsLocalization M R := (isAffineOpen_top X).isLocalization_stalk z
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨⟨a,d⟩,e⟩ := IsLocalization.surj M π
  exact ⟨a,e ▸ (associated_mul_unit_right π _ (IsLocalization.map_units R d)).irreducible hπ⟩

private theorem pointedEtale_uniformizer [IsDiscreteValuationRing (X.presheaf.stalk (s default))]
    (a : Γ(X,⊤)) (ha : Irreducible (X.presheaf.germ ⊤ (s default) trivial a))
    (V : X.Etale) (y : (Φ).fiber.obj V) :
    let t := y.left (default : Spec (.of Ω))
    ∃ (_ : IsDomain (V.left.presheaf.stalk t)) (_ : IsDiscreteValuationRing (V.left.presheaf.stalk t)),
      Irreducible (V.left.presheaf.germ ⊤ t trivial (V.hom.appTop a)) := by
  let t : V.left := y.left (default : Spec (.of Ω))
  let f : V.left ⟶ X := V.hom
  have : Etale f := V.prop
  have ft : f t = s default := congrArg (fun k : Spec (.of Ω) ⟶ X ↦ k default) (Over.w y)
  let R := X.presheaf.stalk (f t)
  let S := V.left.presheaf.stalk t
  have dvr : IsDiscreteValuationRing R := by
    change IsDiscreteValuationRing (X.presheaf.stalk (f t))
    rw [ft]
    infer_instance
  have π : Irreducible (X.presheaf.germ ⊤ (f t) trivial a) := by rwa [ft]
  let := (f.stalkMap t).hom.toAlgebra
  have : Module.Flat R S := Flat.stalkMap f t
  have : Algebra.EssFiniteType R S := LocallyOfFiniteType.stalkMap f t
  have : Algebra.FormallyUnramified R S := FormallyUnramified.stalkMap f t
  have : IsLocalHom (algebraMap R S) := inferInstanceAs (IsLocalHom (f.stalkMap t).hom)
  obtain ⟨dom,dv,irr⟩ := cartier_unramifiedLocalDVR (S := S) π
  exact ⟨dom,dv,f.germ_stalkMap_apply ⊤ t trivial a ▸ irr⟩

/-- A global function whose ordinary germ is a uniformizer remains a
uniformizer of the geometric discrete valuation ring. -/
theorem etaleCartier_affineUniformizerData
    [IsDiscreteValuationRing (X.presheaf.stalk (s default))] (a : Γ(X,⊤))
    (ha : Irreducible (X.presheaf.germ ⊤ (s default) trivial a)) :
    ∃ (_ : IsDomain (etaleCartierRingGerm s)) (_ : IsDiscreteValuationRing (etaleCartierRingGerm s)),
      Irreducible (baseEtaleRingHom s a) := by
  have localData := pointedEtale_uniformizer s a ha
  have dom : IsDomain (etaleCartierRingGerm s) := etaleRingGerm_domain_of_neighbourhoods s
    (fun V y ↦ (localData V y).choose)
  let p := baseEtaleRingHom s a
  let b : (Φ).fiber.obj (baseObject X) := Over.homMk s (Category.comp_id _)
  have p0 : p ≠ 0 := by
    intro h
    apply ha.ne_zero
    exact ((etaleRingGerm_eq_iff_zariski s (baseObject X) b a 0).mp (h.trans (map_zero _).symm)).trans (map_zero _)
  have pu : ¬ IsUnit p := by
    intro u
    have unit : IsUnit (s.appTop a) := baseEtaleRingHom_evaluation s a ▸ u.map (etaleRingGermEvaluation s).hom
    have pre := (s.preimage_basicOpen_top a).trans ((Spec (.of Ω)).basicOpen_of_isUnit unit)
    have hmem : s default ∈ X.basicOpen a := show (default : Spec (.of Ω)) ∈ s ⁻¹ᵁ X.basicOpen a by rw [pre]; trivial
    exact ha.not_isUnit ((X.mem_basicOpen' a ⟨s default,trivial⟩).mp hmem)
  suffices all : ∀ {z : etaleCartierRingGerm s}, z ≠ 0 → ∃ n : ℕ, Associated (p^n) z by
    exact ⟨dom,cartier_discreteValuation_of_powers p0 pu all,cartier_irreducible_of_powers p0 pu all⟩
  intro z nz
  obtain ⟨V,aff,y,v,rfl⟩ := affineRingGermRepresentative s (O) z
  let t : V.left := y.left (default : Spec (.of Ω))
  obtain ⟨d,dv,irr⟩ := localData V y
  have n : V.left.presheaf.germ ⊤ t trivial v ≠ 0 := by
    intro h
    exact nz (((etaleRingGerm_eq_iff_zariski s V y v 0).mpr (h.trans (map_zero _).symm)).trans (map_zero _))
  obtain ⟨k,ord⟩ := IsDiscreteValuationRing.associated_pow_irreducible n irr
  obtain ⟨u,e⟩ := ord.symm
  let g := affineZariskiToEtaleGerm s V y
  refine ⟨k,Units.map g.toMonoidHom u,?_⟩
  have eq := congrArg g e
  rw [map_mul,map_pow,affineZariskiToEtaleGerm_germ,affineZariskiToEtaleGerm_germ,etaleRingGerm_appTop] at eq
  exact eq

/-- A geometric étale stalk of an affine integral scheme above a Zariski DVR is itself a DVR. -/
theorem etaleCartier_affineGeometricDVR [IsAffine X] [IsDiscreteValuationRing (X.presheaf.stalk (s default))] :
    ∃ (_ : IsDomain (etaleCartierRingGerm s)), IsDiscreteValuationRing (etaleCartierRingGerm s) := by
  obtain ⟨a,ha⟩ := etaleCartier_exists_affineUniformizer s
  obtain ⟨d,dv,_⟩ := etaleCartier_affineUniformizerData s a ha
  exact ⟨d,dv⟩

/-- The geometric étale local ring above an ordinary DVR is itself a DVR
on any integral scheme. -/
theorem etaleCartier_geometricDVR [IsDiscreteValuationRing (X.presheaf.stalk (s default))] :
    ∃ (_ : IsDomain (etaleCartierRingGerm s)), IsDiscreteValuationRing (etaleCartierRingGerm s) := by
  let V := X.affineCover.X (X.affineCover.idx (s default))
  let i : V ⟶ X := X.affineCover.f (X.affineCover.idx (s default))
  have hi : s default ∈ Set.range i := X.affineCover.covers (s default)
  let q := liftPointToOpen i s hi
  have fac : q ≫ i = s := liftPointToOpen_fac i s hi
  let t := q default
  have : Nonempty V := ⟨t⟩
  have : IsIntegral V := isIntegral_of_isOpenImmersion i
  have ft : i t = s default := congrArg (fun k : Spec (.of Ω) ⟶ X ↦ k default) fac
  have : IsDiscreteValuationRing (X.presheaf.stalk (i t)) := by rw [ft]; infer_instance
  let e := (asIso (i.stalkMap t)).commRingCatIsoToRingEquiv
  have : IsDiscreteValuationRing (V.presheaf.stalk t) :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e
  obtain ⟨d,dv⟩ := etaleCartier_affineGeometricDVR q
  let E : etaleCartierRingGerm q ≅ etaleCartierRingGerm s :=
    (etaleCartier_openRingGermIso i q).symm ≪≫ eqToIso (congrArg etaleCartierRingGerm fac)
  have dom : IsDomain (etaleCartierRingGerm s) := E.commRingCatIsoToRingEquiv.isDomain_iff.mp d
  exact ⟨dom,IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing E.commRingCatIsoToRingEquiv⟩

/-- The normalized Cartier order at a geometric point above an ordinary
Zariski DVR, computed on the full small étale site. -/
def etaleCartierZariskiDVRStalkOrder [IsDiscreteValuationRing (X.presheaf.stalk (s default))]
    (nongeneric : s default ≠ genericPoint X) :
    ((Φ).sheafFiber (A := AddCommGrpCat.{0})).obj (etaleCartierSequence X).X₃ ≃+ ℤ := by
  let dom := (etaleCartier_geometricDVR s).choose
  let dv := (etaleCartier_geometricDVR s).choose_spec
  exact etaleCartierNonGenericStalkOrder s nongeneric

end DimensionGrowth.EtaleCompactSections
