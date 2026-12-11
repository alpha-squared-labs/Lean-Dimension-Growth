/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.AmbientSecantChoices
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicParameters
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceTangentTests

/-! A space of directions transverse to an integral set at one smooth
point projects the set dominantly to its quotient. This criterion lets
one replace the rows of a secant frame by actual points of the set. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n d c : ℕ}

private def frameNormal (f : Fin c → Poly k n) (w : Fin c → Vec k n) : Poly k n :=
  (Matrix.of fun i j ↦ ∑ l, C (w j l)*pderiv l (f i)).det

omit [CharZero k] in
private theorem frameNormal_value (f : Fin c → Poly k n) (w : Fin c → Vec k n) (x : Vec k n) :
    eval x (frameNormal f w)=(Matrix.of fun i j ↦ (jacobian f x).mulVec (w j) i).det := by
  rw [frameNormal,RingHom.map_det]
  congr 1
  ext i j
  simp [jacobian,mulVec,dotProduct,mul_comm]

private theorem tangent_add_directions {S : Set (Vec k n)} (prime : (vanishingIdeal k S).IsPrime)
    (dim : affineDim S=d) (size : d+c=n) (f : Fin c → Poly k n) (eqs : ∀ i, f i∈vanishingIdeal k S)
    (w : Fin c → Vec k n) {x : Vec k n} (on : x∈S) (unit : eval x (frameNormal f w)≠0) :
    curveConeTangent (vanishingIdeal k S) x ⊔ Submodule.span k (Set.range w)=⊤ := by
  let H := (jacobian f x).mulVecLin
  let V := Submodule.span k (Set.range w)
  let T := curveConeTangent (vanishingIdeal k S) x
  have cols : LinearIndependent k (fun j ↦ H (w j)) :=
    Matrix.linearIndependent_cols_of_det_ne_zero ((frameNormal_value f w x) ▸ unit)
  have onto : V.map H=⊤ := by
    rw [show V.map H=Submodule.span k (Set.range fun j ↦ H (w j)) by
      dsimp only [V]
      rw [Submodule.map_span,←Set.range_comp]; rfl]
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card cols,Fintype.card_fin,finrank_fin_fun]
  have all : H.range=⊤ := top_unique (onto ▸ (LinearMap.map_le_range (p:=V) (f:=H)))
  have kernelSize : finrank k H.ker=d := by
    have rank := H.finrank_range_add_finrank_ker
    rw [all,finrank_top,finrank_fin_fun,finrank_fin_fun] at rank
    omega
  have sub : T≤H.ker := by
    intro v hv
    ext i
    have kill := (mem_curveConeTangent ..).mp hv _ (eqs i)
    rw [eval_polar_eq_dot_gradient] at kill
    exact (dotProduct_comm ..).trans kill
  have same : T=H.ker := Submodule.eq_of_le_of_finrank_le sub (kernelSize ▸ primeSet_tangent_lower prime dim on)
  apply top_unique
  intro v _
  obtain ⟨w',hw',equal⟩ := (show H v∈V.map H from onto ▸ Submodule.mem_top)
  apply Submodule.mem_sup.mpr
  refine ⟨v-w',?_,w',hw',sub_add_cancel ..⟩
  change v-w'∈T
  rw [same,LinearMap.mem_ker,map_sub,equal,sub_self]

/-- If the normal derivative matrix on the given directions is
invertible at one point, every nonempty polynomial open of affine
space meets the sum of the original set and their linear span. -/
theorem primeSet_transverseDirections_dense {S : Set (Vec k n)} (prime : (vanishingIdeal k S).IsPrime)
    (dim : affineDim S=d) (size : d+c=n) (f : Fin c → Poly k n) (eqs : ∀ i, f i∈vanishingIdeal k S)
    (p : Vec k n) (on : p∈S) (w : Fin c → Vec k n)
    (unit : (Matrix.of fun i j ↦ (jacobian f p).mulVec (w j) i).det≠0)
    (A : Poly k n) (nz : A≠0) :
    ∃ x∈S, ∃ v∈Submodule.span k (Set.range w), eval (x+v) A≠0 := by
  classical
  let V := Submodule.span k (Set.range w)
  let Y := {z | ∃ x∈S, ∃ v∈V, x+v=z}
  by_contra! miss
  obtain ⟨_,tests⟩ := finiteTangentTests A nz
  obtain ⟨⟨B,j⟩,_,van,_,⟨x,hx,v,hv,rfl⟩,active⟩ :=
    tests Y ⟨p, p,on,0,V.zero_mem,add_zero p⟩ (by rintro _ ⟨x,hx,v,hv,rfl⟩; exact miss x hx v hv)
  let D := frameNormal f w
  let G := affineTranslate v (pderiv j B)
  have nonD : D∉vanishingIdeal k S := fun h ↦ unit ((frameNormal_value f w p).symm.trans (h p on))
  have nonG : G∉vanishingIdeal k S := fun h ↦ active ((affineTranslate_eval v x _).symm.trans (h x hx))
  obtain ⟨y,hy,nonzero⟩ : ∃ y∈S, eval y (D*G)≠0 := by
    by_contra! h
    exact (prime.mem_or_mem (show D*G∈vanishingIdeal k S from h)).elim nonD nonG
  rw [map_mul,mul_ne_zero_iff] at nonzero
  let g := gradientAt B (y+v)
  let l := dotProductEquiv k (Fin n) g
  have trans (u z : Vec k n) : gradientAt (affineTranslate u B) z=gradientAt B (z+u) := by
    funext i
    exact (congrArg (eval z) (affineTranslate_pderiv i u B)).trans (affineTranslate_eval u z _)
  have mem : affineTranslate v B∈vanishingIdeal k S := fun a ha ↦
    (affineTranslate_eval v a B).trans (van _ ⟨a,ha,v,hv,rfl⟩)
  have left : curveConeTangent (vanishingIdeal k S) y≤l.ker := by
    intro u hu
    have kill := (mem_curveConeTangent ..).mp hu _ mem
    rw [eval_polar_eq_dot_gradient,trans] at kill
    exact (dotProduct_comm g u).trans kill
  have right : V≤l.ker := by
    intro u hu
    have h (z : Vec k n) (hz : z∈V) : eval z (affineTranslate y B)=0 :=
      (affineTranslate_eval y z B).trans (add_comm z y ▸ van _ ⟨y,hy,z,hz,rfl⟩)
    have kill := polar_vanishes_on_subspace h hu v hv
    rw [eval_polar_eq_dot_gradient,trans,add_comm v y] at kill
    exact (dotProduct_comm g u).trans kill
  have full := tangent_add_directions prime dim size f eqs w hy nonzero.1
  have zero : l (Pi.single j 1)=0 := (sup_le left right) (full.symm ▸ Submodule.mem_top)
  apply nonzero.2
  rw [show eval y G=eval (y+v) (pderiv j B) from affineTranslate_eval ..]
  simpa [l,g,dotProductEquiv,dotProduct,Pi.single_apply,gradientAt,mul_ite] using zero

end DimensionGrowth
