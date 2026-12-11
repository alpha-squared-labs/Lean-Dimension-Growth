/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannProjectionPencil
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.AmbientReducedSections
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.AmbientTwoScrolls
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientInnerProjectionDegree

/-! The common three-space for the ambient complete intersection and
the marked points of the inner image. All restrictions below use the
four pivot coordinates of the chosen Grassmann graph. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth.SpanningCubicProjection

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n s a δ : ℕ}
variable {F : Poly k (n+1)} {S : Set (Vec k (n+1))} {p : Vec k (n+1)}

/-- A marked graph exists in every prescribed nonempty principal open,
including simultaneous tests for the ambient component sections. -/
theorem fiveMarksInOpen (P : SpanningCubicProjection F S p) (e : Fin 4 ⊕ Fin s ≃ Fin n)
    (positive : 0<s) (degree : coneDegree P.imageClosure s δ) (high : 5≤δ)
    (A : Poly k (4*s)) (nz : A≠0) :
    ∃ (W : Vec k (4*s)) (T : Finset (Point k 4)), eval W A≠0 ∧ P.fiveMarks (chartSectionMap e W) T := by
  have size : 4+s=n := by simpa using Fintype.card_congr e
  let U := Fin.tail '' (P.frame ⁻¹' S)
  let I := vanishingIdeal k U
  obtain ⟨prime,spans⟩ := innerProjection_imageGeometry P.component.2.1 P.spans
  let _ : I.IsPrime := prime
  have same : vanishingIdeal k P.imageClosure=I := IsPrime.vanishingIdeal_zeroLocus I
  have closed : closedCone P.imageClosure := ⟨by change zeroLocus k _=_; rw [same]; rfl,fun t _ ↦ P.imageClosure_scale t⟩
  have span : Submodule.span k P.imageClosure=⊤ := top_unique
    (spans ▸ Submodule.span_mono (zeroLocus_vanishingIdeal_le U))
  obtain ⟨_,B,small,test⟩ := P.componentBoundary (by omega : s+4=n)
  obtain ⟨W,c,M,good,nc,num,mark⟩ := grassmannOpen_degreePoints e positive closed (same.symm ▸ prime)
    span degree (by omega) A nz B small
  have marks := P.fiveMarks_of_vectors (chartSectionMap e W) (chartSectionMap_injective e W) M
    (by omega) (fun v hv ↦ ?_) (fun v hv w hw collinear ↦ ?_)
  · obtain ⟨T,hT⟩ := marks
    exact ⟨W,T,good,hT⟩
  · obtain ⟨vz,away,on,val⟩ := mark v hv
    exact ⟨fun zero ↦ nc (val.symm.trans (congrFun zero _)),(chartSectionMap_range e W).ge on,
      vz,test v vz away⟩
  · obtain ⟨t,eq⟩ := Submodule.mem_span_singleton.mp collinear
    have scale := congrFun eq (e (.inl 0))
    change t*v (e (.inl 0))=w (e (.inl 0)) at scale
    rw [(mark v hv).2.2.2,(mark w hw).2.2.2] at scale
    have one : t=1 := mul_right_cancel₀ nc (scale.trans (one_mul c).symm)
    simpa only [one,one_smul] using eq.symm

/-- The two restricted equations are coprime and generate a radical
ideal on the same graph as five distinct points of the inner image.
An extra principal-open requirement on that graph is retained. -/
theorem reducedMarkedThreeSpace (P : SpanningCubicProjection F S p)
    (dim : affineDim S=↑(n-3)) (e : Fin 4 ⊕ Fin (s+1) ≃ Fin n)
    (degree : coneDegree P.imageClosure (s+1) δ) (high : 5≤δ)
    (A : Poly k (4*(s+1))) (nz : A≠0) :
    ∃ (W : Vec k (4*(s+1))) (T : Finset (Point k 4)), let L := chartSectionMap e W
      eval W A≠0 ∧ P.fiveMarks L T ∧ linearPullback L P.quadric≠0 ∧
        IsRelPrime (linearPullback L P.quadric) (linearPullback L P.residual) ∧
        (Ideal.span {linearPullback L P.quadric,linearPullback L P.residual}).IsRadical ∧
        dimAtMost (singularCI ![linearPullback L P.quadric,linearPullback L P.residual]) 1 := by
  obtain ⟨D,nD,red⟩ := P.reducedThreeSpaceOpen dim e
  obtain ⟨W,T,openSet,marks⟩ := P.fiveMarksInOpen e (Nat.succ_pos _) degree high (A*D) (mul_ne_zero nz nD)
  rw [map_mul,mul_ne_zero_iff] at openSet
  exact ⟨W,T,openSet.1,marks,red W openSet.2⟩

/-- For any smooth centre on the original component of degree at least
six there is a reduced marked section. Existence of this section does
not require any generic integrality assumption on component cuts. -/
theorem smoothCentre_reducedMarks (P : SpanningCubicProjection F S p)
    (wide : 7≤n) (dim : affineDim S=↑(n-3)) (point : p∈S)
    (smooth : finrank k (curveConeTangent (vanishingIdeal k S) p)=n-3)
    (degree : coneDegree S (n-4) a) (high : 6≤a) (e : Fin 4 ⊕ Fin (s+1) ≃ Fin n)
    (A : Poly k (4*(s+1))) (nz : A≠0) :
    ∃ (W : Vec k (4*(s+1))) (T : Finset (Point k 4)), let L := chartSectionMap e W
      eval W A≠0 ∧ P.fiveMarks L T ∧ linearPullback L P.quadric≠0 ∧
        IsRelPrime (linearPullback L P.quadric) (linearPullback L P.residual) ∧
        (Ideal.span {linearPullback L P.quadric,linearPullback L P.residual}).IsRadical ∧
        dimAtMost (singularCI ![linearPullback L P.quadric,linearPullback L P.residual]) 1 := by
  have size : 4+(s+1)=n := by simpa using Fintype.card_congr e
  obtain ⟨b,deg,lower⟩ := P.imageDegree_lower wide point smooth degree
  exact P.reducedMarkedThreeSpace dim e ((show n-4=s+1 by omega) ▸ deg) (by omega) A nz

/-- It suffices to find a nonempty open of integral spanning sections
for each ambient component containing the inner image. Finiteness of
the component set lets all these opens and all five marks be imposed
on the same graph. The two resulting ambient components are exactly
the two degree-three scrolls of the complete intersection. -/
theorem twoScrolls_of_componentSectionOpens (P : SpanningCubicProjection F S p)
    (minimal : Claim.minimalDegree) (dim : affineDim S=↑(n-3)) (e : Fin 4 ⊕ Fin (s+1) ≃ Fin n)
    (degree : coneDegree P.imageClosure (s+1) δ) (high : 5≤δ)
    (sections : ∀ J∈(Ideal.span {P.quadric,P.residual}).minimalPrimes, P.imageClosure⊆zeroLocus k J →
      ∃ A : Poly k (4*(s+1)), A≠0 ∧ ∀ W, eval W A≠0 →
        let V := (J.map (linearPullback (chartSectionMap e W)).toRingHom).radical
        V.IsPrime ∧ ∀ f∈V, f.IsHomogeneous 1 → f=0) :
    ∃ J₁ J₂ : Ideal (Poly k n),
      (Ideal.span {P.quadric,P.residual}).minimalPrimes={J₁,J₂} ∧
      J₁≠J₂ ∧ P.imageClosure⊆zeroLocus k J₁ ∧ P.imageClosure⊆zeroLocus k J₂ ∧
      DimDegree J₁ (n-3) 3 ∧ DimDegree J₂ (n-3) 3 ∧ scroll (zeroLocus k J₁) ∧ scroll (zeroLocus k J₂) := by
  classical
  let D := Ideal.span {P.quadric,P.residual}
  let comps := {J∈D.minimalPrimes | P.imageClosure⊆zeroLocus k J}
  let _ := (D.finite_minimalPrimes_of_isNoetherianRing.subset (show comps⊆D.minimalPrimes from fun _ h ↦ h.1)).fintype
  choose A nz good using fun J : comps ↦ sections J.val J.property.1 J.property.2
  have size : 4+(s+1)=n := by simpa using Fintype.card_congr e
  obtain ⟨W,T,hit,marks,nq,rel,red,_⟩ := P.reducedMarkedThreeSpace dim e degree high (∏ J : comps, A J)
    (Finset.prod_ne_zero_iff.mpr fun J _ ↦ nz J)
  rw [map_prod,Finset.prod_ne_zero_iff] at hit
  obtain ⟨J₁,h₁,J₂,h₂,ne,z₁,z₂,_⟩ := P.markedSection_twoAmbient (by omega) _ marks nq rel red
    (fun J hJ contains ↦ good ⟨J,hJ,contains⟩ W (hit _ (Finset.mem_univ _)))
  obtain ⟨all,deg₁,deg₂,scroll₁,scroll₂⟩ := P.twoContainingComponents_scrolls minimal (by omega) J₁ J₂ h₁ h₂ ne z₁ z₂
  exact ⟨J₁,J₂,all,ne,z₁,z₂,deg₁,deg₂,scroll₁,scroll₂⟩

end DimensionGrowth.SpanningCubicProjection
