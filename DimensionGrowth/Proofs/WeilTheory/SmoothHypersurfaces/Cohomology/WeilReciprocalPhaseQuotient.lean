/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.WeilReciprocalPhaseAtlas
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.WeilTerminalPlaneCoordinates

/-! Affine quotient charts on the actual modified universal phase cover,
in the single polynomial ring used for the Jacobian tests. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.WeilDeformation
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {R : Type} [CommRing R] {m d q : ℕ}
local notation "A₂" => Poly (Poly R m) 2
local notation "A₀" => Poly R (m+2)
local notation "e₀" => terminalPlaneEquiv R m
local notation "p₀" => (phaseModifiedAmbient R (m+1) d q).hom

abbrev reciprocalFlatChart (u : Spec (.of (A₂)) ⟶ (phaseModifiedAmbient R (m+1) d q).left) :=
  Spec.map (CommRingCat.ofHom (e₀).toRingHom) ≫ u

instance (u : Spec (.of (A₂)) ⟶ (phaseModifiedAmbient R (m+1) d q).left) [IsOpenImmersion u] :
    IsOpenImmersion (reciprocalFlatChart u) := by
  have : IsIso (Spec.map (CommRingCat.ofHom (e₀).toRingHom)) :=
    inferInstanceAs (IsIso (Scheme.Spec.mapIso (e₀).toRingEquiv.toCommRingCatIso.op).hom)
  unfold reciprocalFlatChart
  infer_instance

theorem reciprocalFlatChart_range (u : Spec (.of (A₂)) ⟶ (phaseModifiedAmbient R (m+1) d q).left) [IsOpenImmersion u] :
    (reciprocalFlatChart u).opensRange = u.opensRange := by
  have : IsIso (Spec.map (CommRingCat.ofHom (e₀).toRingHom)) :=
    inferInstanceAs (IsIso (Scheme.Spec.mapIso (e₀).toRingEquiv.toCommRingCatIso.op).hom)
  exact Scheme.Hom.opensRange_comp_of_isIso _ _

private theorem phaseImageOfSize [IsDomain R] [IsNoetherianRing R] (N : ℕ) (size : q+1 = N)
    (a : Fin (m+1)) (F : Poly R (m+1)) (deg : F.totalDegree ≤ d)
    {v : A₂ →ₐ[Poly R m] A₂} (path : EuclideanPath (Poly R m) d N v)
    (u : Spec (.of (A₂)) ⟶ (phaseModifiedAmbient R (m+1) d N).left) [IsOpenImmersion u]
    (chart : u ≫ (phaseModifiedAmbient R (m+1) d N).hom = planeMap (Poly R m) v ≫ phasePlaneChart R m 0 a.succ 1) :
    (modifiedCoverImmersion R (m+1) d N (finiteRootUnivariate F q)).ker.comap u =
      affineBoundaryIdeal (torusClosureIdeal (v (reciprocalPhaseEquation a F d q))) := by
  subst N
  exact reciprocalPhaseImage a F d q deg path u chart

variable {k : Type} [Field k] [Fintype k]
local notation "R₁" => CoeffRing k (m+1) d
local notation "B₁" => Poly (R₁) m
local notation "A₁" => Poly (B₁) 2
local notation "S₁" => Poly (R₁) (m+2)
local notation "e₁" => terminalPlaneEquiv (R₁) m
local notation "F₁" => universalPhase k (m+1) d
local notation "N₁" => Fintype.card k
local notation "h₁" => Stacks.ArtinSchreier.poly k (F₁)
local notation "p₁" => (phaseModifiedAmbient (R₁) (m+1) d (N₁)).hom
local notation "i₁" => modifiedCoverImmersion (R₁) (m+1) d (N₁) (h₁)
local notation "S" => Spec (.of (R₁))
local notation "P" => projectiveSpaceOver (m+1) (S)
local notation "W" => projectiveSpaceOver 1 (P)
local notation "Fsp" => ((W) ↘ (P)) ⁻¹ᵁ projectiveSpaceOver.standardChart (m+1) (S) 0
local notation "Frt" => projectiveSpaceOver.standardChart 1 (P) 0

/-- The same six exponents compute the original spatial and reciprocal
coordinates, the primitive quotient monomial and the defining ideal of
the scheme-theoretic pullback in a genuine Euclidean chart. -/
theorem universalReciprocalFlatChart (a : Fin (m+1)) {v : A₁ →ₐ[B₁] A₁}
    (path : EuclideanPath (B₁) d (N₁) v)
    (u : Spec (.of (A₁)) ⟶ (phaseModifiedAmbient (R₁) (m+1) d (N₁)).left) [IsOpenImmersion u]
    (chart : u ≫ (p₁) = planeMap (B₁) v ≫ phasePlaneChart (R₁) m 0 a.succ 1) :
    ∃ (flipped : Bool) (s t c e b j : ℕ), b.gcd j = d.gcd (N₁) ∧
      (e₁) (v (X 0)) = terminalMonomial s t ∧ (e₁) (v (X 1)) = terminalMonomial c e ∧
      let Z := terminalMonomial (R:=R₁) s t
      let W' := terminalMonomial (R:=R₁) c e
      let G := terminalPhaseEquation flipped (terminalNumerator a (F₁) d Z) (terminalMonomial b j) W' ((N₁)-1)
      let I := Ideal.span {G}
      let π := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
      ∃ h : Spec (.of ((S₁) ⧸ I)) ⟶ (i₁).image, IsOpenImmersion h ∧
        IsPullback π h (reciprocalFlatChart u) (i₁).imageι ∧
        h ≫ (i₁).imageι ≫ (p₁) ≫ ((W) ↘ (P)) ≫ ((P) ↘ (S)) = Spec.algebraMap (R₁) ((S₁) ⧸ I) ∧
        (h ≫ (i₁).imageι ≫ (p₁)) ⁻¹ᵁ (Fsp) = PrimeSpectrum.basicOpen (Ideal.Quotient.mk I Z) ∧
        (h ≫ (i₁).imageι ≫ (p₁)) ⁻¹ᵁ (Frt) = PrimeSpectrum.basicOpen (Ideal.Quotient.mk I W') := by
  let N := N₁
  let q := N-1
  have nEq : q+1 = N := Nat.sub_add_cancel Fintype.card_pos
  have pos : 0 < q := Nat.sub_pos_of_lt Fintype.one_lt_card
  have path' : EuclideanPath (B₁) d (q+1) v := nEq.symm ▸ path
  obtain ⟨first,b,j,gcd,strict⟩ := universalReciprocalTerminal_ideal a pos path'
  obtain ⟨⟨s,t,space⟩,⟨c,e,root⟩⟩ := euclideanPath_monomialCoordinates path
  have hz : (e₁) (v (X 0)) = terminalMonomial s t := by rw [space,terminalPlane_monomial]
  have hw : (e₁) (v (X 1)) = terminalMonomial c e := by rw [root,terminalPlane_monomial]
  refine ⟨!first,s,t,c,e,b,j,gcd.trans (congrArg (Nat.gcd d) nEq),hz,hw,?_⟩
  intro Z W' G I π
  let f := reciprocalTerminalEquation first (v (X 1)) (v (reciprocalPhaseNumerator a (F₁) d)) (X 0^b*X 1^j) q
  have flatten : (e₁) f = G := by
    cases first <;> simp [f,G,Z,W',reciprocalTerminalEquation,terminalPhaseEquation,terminalPlane_numerator,hz,hw,terminalPlane_monomial,q,N]
  have img : (i₁).ker.comap u = affineBoundaryIdeal (Ideal.span {f}) := by
    have poly : (h₁) = finiteRootUnivariate (F₁) q := by
      simp only [Stacks.ArtinSchreier.poly,finiteRootUnivariate,nEq]
      ring
    rw [poly]
    exact (phaseImageOfSize N nEq a (F₁) (degree_affineFromCoefficients _) path u chart).trans
      (congrArg affineBoundaryIdeal strict)
  have ideal : (i₁).ker.comap (reciprocalFlatChart u) = affineBoundaryIdeal I := by
    rw [reciprocalFlatChart,Scheme.IdealSheafData.comap_comp,img,affineBoundaryIdeal_pull,Ideal.map_span,Set.image_singleton]
    exact congrArg (fun x : S₁ ↦ affineBoundaryIdeal (Ideal.span {x})) flatten
  obtain ⟨h,op,sq⟩ := quotientChart_of_imageIdeal (i₁) (reciprocalFlatChart u) I ideal
  refine ⟨h,op,sq,?_,?_,?_⟩
  · rw [←Category.assoc h,←sq.w,reciprocalFlatChart,Category.assoc,Category.assoc,←Category.assoc u,chart,
      Category.assoc,reciprocalPhasePlane_toBase,←Spec.map_comp,←Spec.map_comp,←Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    change (Ideal.Quotient.mk I) ((e₁) (v (C (C r)))) = _
    rw [show v (C (C r)) = C (C r) from v.commutes _,terminalPlane_const]
    rfl
  all_goals
    rw [←Category.assoc h,←sq.w,reciprocalFlatChart,Category.assoc,Category.assoc,Scheme.Hom.comp_preimage,Scheme.Hom.comp_preimage]
    first
    | rw [(reciprocalPhaseChart_opens (R₁) m a d (N₁) u chart).1,SpecMap_preimage_basicOpen,SpecMap_preimage_basicOpen]
      exact congrArg (fun x : S₁ ↦ PrimeSpectrum.basicOpen (Ideal.Quotient.mk I x)) hz
    | rw [(reciprocalPhaseChart_opens (R₁) m a d (N₁) u chart).2,SpecMap_preimage_basicOpen,SpecMap_preimage_basicOpen]
      exact congrArg (fun x : S₁ ↦ PrimeSpectrum.basicOpen (Ideal.Quotient.mk I x)) hw

end DimensionGrowth.WeilDeformation
