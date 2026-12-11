/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.InnerProjectionDegreeDrop
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientInnerProjectionDegree

/-! In the degree-five equality case of the classification for a spanning singular component,
inner projection from a smooth point produces a spanning quartic in codimension three. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth
namespace SpanningCubicProjection

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n a b : ℕ}
variable {F : Poly k (n+1)} {S : Set (Vec k (n+1))} {p : Vec k (n+1)}

/-- Projection of the spanning singular component loses exactly one
unit of degree at any smooth centre used in the classification for a spanning singular component. -/
theorem degreeLoss_exact (P : SpanningCubicProjection F S p) (wide : 7≤n) (point : p∈S)
    (smooth : finrank k (curveConeTangent (vanishingIdeal k S) p)=n-3)
    (original : coneDegree S (n-4) a) (image : coneDegree P.imageClosure (n-4) b) : a=b+1 := by
  let U := P.frame ⁻¹' S
  let I := vanishingIdeal k U
  have closedI : zeroLocus k I=U := P.component.1.1
  let J := vanishingIdeal k (Fin.tail '' U)
  let e : Vec k (n+1) := Pi.single 0 1
  let L := LinearMap.funLeft k k (Fin.succ : Fin n → Fin (n+1))
  have projI := spanningCone_projectiveIdeal P.component.1 P.component.2.1 P.spans (by omega)
  have degI : DimDegree I (n-4) a := by
    rw [show I=linearChangeIdeal P.frame (vanishingIdeal k S) from vanishingIdeal_preimage_linearFrame S P.frame]
    exact linearChangeIdeal_dimDegree P.frame original
  obtain ⟨prime,span⟩ := innerProjection_imageGeometry P.component.2.1 P.spans
  let _ : J.IsPrime := prime
  have same : vanishingIdeal k P.imageClosure=J := IsPrime.vanishingIdeal_zeroLocus J
  have coneZ : closedCone P.imageClosure := ⟨by change zeroLocus k _=zeroLocus k J; rw [same],
    fun c _ hx ↦ P.imageClosure_scale c hx⟩
  have full : Submodule.span k P.imageClosure=⊤ := top_unique (span ▸ Submodule.span_mono (zeroLocus_vanishingIdeal_le _))
  have projJ : IsProjectiveIdeal J := same ▸ spanningCone_projectiveIdeal coneZ (same.symm ▸ prime) full (by omega)
  have degJ : DimDegree J (n-4) b := same ▸ image
  have lowerI := spanningCone_degree_ge_codimension P.component.1 P.component.2.1 P.spans degI (c:=4) (by omega)
  have lowerJ := spanningCone_degree_ge_codimension coneZ (same.symm ▸ prime) full image (c:=3) (by omega)
  have ker : L.ker=k ∙ e := by
    apply le_antisymm _ ((Submodule.span_singleton_le_iff_mem ..).mpr (by ext i; simp [L,e,Fin.succ_ne_zero]))
    intro x hx
    refine Submodule.mem_span_singleton.mpr ⟨x 0,?_⟩
    funext i
    cases i using Fin.cases with
    | zero => simp [e]
    | succ i => simpa [L,e,Fin.succ_ne_zero] using (congrFun (show L x=0 from hx) i).symm
  have ne : e≠0 := fun h ↦ (one_ne_zero : (1:k)≠0) (by simpa [e] using congrFun h 0)
  have atCentre : e∈zeroLocus k I := by
    rw [closedI]
    change P.frame e∈S
    rwa [show P.frame e=p from P.centre]
  have visible (x) (hx : x∈zeroLocus k I) : L x∈zeroLocus k J :=
    zeroLocus_vanishingIdeal_le _ ⟨x,closedI.le hx,rfl⟩
  obtain ⟨j,small⟩ := P.inverseBoundary (by omega)
  let B := {x∈P.imageClosure | eval x (pderiv j P.quadric)=0}
  have strict := innerProjection_imageDegree_lt I J projI projJ degI degJ (by omega) (by omega) L e ne atCentre ker visible B small (by
    intro y hy outside
    have reg : gradientAt P.quadric y j≠0 := fun h ↦ outside ⟨hy,h⟩
    let z : Vec k (n+1) := Fin.cons (-gradientAt P.residual y j / gradientAt P.quadric y j) y
    have belongs := innerProjection_closureInverse P.component.1 P.component.2.2.1 hy j reg
    have tailz : L z=y := by
      funext i
      change z i.succ=y i
      simp [z]
    refine ⟨z,⟨closedI.ge belongs,tailz⟩,fun x ⟨hx,tails⟩ ↦ ?_⟩
    change Fin.tail x=y at tails
    have sing : Fin.cons (x 0) y∈singularCone (innerProjectionForm P.quadric P.residual) := by
      rw [←tails,Fin.cons_self_tail]; exact P.component.2.2.1 (closedI.le hx)
    have head := ((innerProjection_inverseChart P.quadric P.residual y j reg (x 0)).mp sing).2
    exact (Fin.cons_self_tail x).symm.trans (by rw [head,tails]))
  exact (P.degreeLoss_le_one wide point smooth original image).antisymm (by omega)

/-- The quintic case left in `Claim.ambientSpanRecognition` has a quartic inner image of the same
projective dimension and codimension three. -/
theorem quinticImage_quartic (P : SpanningCubicProjection F S p) (wide : 7≤n) (point : p∈S)
    (smooth : finrank k (curveConeTangent (vanishingIdeal k S) p)=n-3)
    (quintic : coneDegree S (n-4) 5) : coneDegree P.imageClosure (n-4) 4 := by
  obtain ⟨b,degree,_⟩ := P.imageDegree_lower wide point smooth quintic
  have exactLoss := P.degreeLoss_exact wide point smooth quintic degree
  exact (show b=4 by omega) ▸ degree

end SpanningCubicProjection
end DimensionGrowth
