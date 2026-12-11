/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeRulingPolynomials
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.ScrollRecognitionFromMinors
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectiveChartDegree

/-! On a nonempty principal open the finite-parameter polynomial graph
recovers every point of the source. Thus its closure is the whole source. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.ScrollBlocks
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n r d c : ℕ}
    {a : Fin r → ℕ} {L : Vec k n ≃ₗ[k] ((i : Fin r) → Fin (a i+1) → k)}
    {S : Set (Vec k (n+1))}

namespace RulingProjection

/-- The intrinsic minimal-degree projection supplies all the data for
the ruling calculation in any frame taking its tangent image to infinity. -/
@[expose] def ofMinimalDegree (cl : closedCone S) (pr : (vanishingIdeal k S).IsPrime) (sp : Submodule.span k S=⊤)
    (deg : coneDegree S d (c+2)) (size : d+c+1=n) (p : Vec k (n+1)) (on : p∈S)
    (nonvertex : ∃ x∈S,∃ t : k,x+t • p∉S) (T : Vec k (n+1) →ₗ[k] Vec k n)
    (R : Vec k n →ₗ[k] Vec k (n+1)) (split : ∀ y,T (R y)=y) (ker : T.ker=k ∙ p)
    (repr : zeroLocus k (vanishingIdeal k (T '' S))=zeroLocus k (vanishingIdeal k (scrollParameters a L)))
    (exceptional : (curveConeTangent (vanishingIdeal k S) p).map T=rulingPlane a L none) :
    RulingProjection S a L where
  p := p
  on := on
  T := T
  R := R
  split := split
  ker := ker
  normals := (minimalDegree_innerProjection_normalRange cl pr sp deg size p on nonvertex T R split ker).trans
    (congrArg Submodule.dualAnnihilator exceptional)
  image := repr ▸ zeroLocus_vanishingIdeal_le _
  quadrics := fun x ↦ (minimalDegree_quadricLocus cl pr sp deg (by omega) x).mpr

variable (D : RulingProjection S a L)

/-- The bounded-degree graph over the affine base has the same vanishing
ideal as the source, including points over the exceptional plane. -/
theorem polynomialGraph_dense (cl : algebraicSet S) (pr : (vanishingIdeal k S).IsPrime)
    (inside : D.T '' S⊆zeroLocus k (vanishingIdeal k (scrollParameters a L))) (h : Fin r) (pos : 0<a h)
    (b : Fin r → Polynomial k) (graph : ∀ t u,D.R (rulingMap a L (some t) u)+(∑ i,u i*(b i).eval t) • D.p∈S) :
    vanishingIdeal k {x | ∃ t u,x=D.R (rulingMap a L (some t) u)+(∑ i,u i*(b i).eval t) • D.p}=
      vanishingIdeal k S := by
  classical
  let G (t : k) (u : Vec k r) := D.R (rulingMap a L (some t) u)+(∑ i,u i*(b i).eval t) • D.p
  have tp : D.T D.p=0 := LinearMap.mem_ker.mp (D.ker ▸ Submodule.mem_span_singleton_self D.p)
  have sectionG (t u) : D.T (G t u)=rulingMap a L (some t) u := by simp [G,D.split,tp]
  let j : Fin (a h) := ⟨0,pos⟩
  let H := linearPullback D.T (entry a L ⟨h,0⟩)
  have value (x) : eval x H=L (D.T x) h 0 := (eval_linearPullback ..).trans (eval_entry ..)
  have nd : H∉vanishingIdeal k S := by
    intro kill
    have e : eval (G 0 (Pi.single h 1)) H=0 := kill _ (graph ..)
    simp [value,sectionG,rulingMap_finite] at e
  apply le_antisymm _ (vanishingIdeal_anti_mono (by rintro _ ⟨t,u,rfl⟩;exact graph t u))
  apply vanishingIdeal_le_prime_of_open _ pr H nd
  intro x hx regular
  rw [cl] at hx
  have nz : L (D.T x) h 0≠0 := value x ▸ regular
  let y := D.T x
  let t := L y h j.succ/L y h 0
  let u : Vec k r := fun i ↦ L y i 0
  have on := inside (Set.mem_image_of_mem D.T hx)
  have recurrence (i : Fin r) (z : Fin (a i)) : L y i z.succ=L y i z.castSucc*t := by
    have e := on (minor a L ⟨h,j⟩ ⟨i,z⟩) (minorIdeal_le a L (minor_mem a L _ _))
    change eval y (minor a L ⟨h,j⟩ ⟨i,z⟩)=0 at e
    simp only [minor,upper,lower,map_sub,map_mul,eval_entry,sub_eq_zero] at e
    dsimp only [t]
    rw [←mul_div_assoc,eq_div_iff nz,mul_comm _ (L y h 0)]
    exact e
  have base : y=rulingMap a L (some t) u := by
    apply L.injective
    ext i z
    rw [rulingMap_finite]
    induction z using Fin.induction with
    | zero => simp [u]
    | succ z ih => rw [recurrence,ih,Fin.val_castSucc,Fin.val_succ,pow_succ,mul_assoc]
  obtain ⟨q,coord⟩ := D.coordinateNormal h j
  have dx : x-D.R y∈D.T.ker := by rw [LinearMap.mem_ker,map_sub,D.split,sub_self]
  obtain ⟨s,shift⟩ := Submodule.mem_span_singleton.mp (D.ker ▸ dx)
  have lift : D.R y+s • D.p=x := by rw [shift];abel
  have val (s : k) (hs : D.R y+s • D.p∈S) :
      eval y (linearPullback D.R q.val)+s*L y h 0=0 := by
    have e : eval (D.R y+s • D.p) q.val=0 := q.property.2 _ hs
    rw [innerProjectionNormal_graph D.p D.on,coord] at e
    exact e
  have actual := val s (lift ▸ hx)
  have model := val (∑ i,u i*(b i).eval t) (by rw [base];exact graph t u)
  have eq := mul_right_cancel₀ nz (add_left_cancel (actual.trans model.symm))
  exact ⟨t,u,by rw [←base,←eq,lift]⟩

end RulingProjection
end DimensionGrowth.ScrollBlocks
