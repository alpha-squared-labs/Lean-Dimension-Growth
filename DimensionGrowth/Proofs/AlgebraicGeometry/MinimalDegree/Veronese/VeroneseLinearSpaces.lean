/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Veronese.VeroneseConeCodimension
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientMarkedProjection
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AmbientSpanDegreeBound
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! The Veronese surface contains no projective line. A cone over it
therefore cannot contain a projective hyperplane of its own dimension. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] {n d : ℕ}

private def squarePoint (x : Vec k 3) : Vec k 6 :=
  ![x 0^2,x 0*x 1,x 0*x 2,x 1^2,x 1*x 2,x 2^2]

private def squareEntry (u : Vec k 6) : Mat k 3 :=
  !![u 0,u 1,u 2;u 1,u 3,u 4;u 2,u 4,u 5]

private theorem squareEntry_point (x : Vec k 3) (i j : Fin 3) :
    squareEntry (squarePoint x) i j=x i*x j := by
  fin_cases i <;> fin_cases j <;> simp [squareEntry,squarePoint,pow_two] <;> ring

private theorem squarePoint_commonRay (a b h : Vec k 3)
    (sum : squarePoint a+squarePoint b=squarePoint h) (na : a≠0) :
    squarePoint b∈k ∙ squarePoint a := by
  obtain ⟨i,unit⟩ : ∃ i,a i≠0 := by by_contra! z;exact na (funext z)
  have pair (i j : Fin 3) : a i*a j+b i*b j=h i*h j := by
    rw [←squareEntry_point,←squareEntry_point,←squareEntry_point]
    rw [←sum]
    fin_cases i <;> fin_cases j <;> rfl
  have cross (j : Fin 3) : a i*b j=a j*b i := by
    have z : (a i*b j-a j*b i)^2=0 := by
      calc
        _ = (a i*a i+b i*b i)*(a j*a j+b j*b j)-(a i*a j+b i*b j)^2 := by ring
        _ = 0 := by rw [pair,pair,pair];ring
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2≠0)).mp z)
  have scalar (j) : b j=(b i/a i)*a j := by
    field_simp
    linear_combination cross j
  refine Submodule.mem_span_singleton.mpr ⟨(b i/a i)^2,?_⟩
  funext j
  fin_cases j <;> simp [squarePoint,Pi.smul_apply,smul_eq_mul,scalar 0,scalar 1,scalar 2] <;> ring

/-- The vector subspaces contained in the affine Veronese cone in six
coordinates have dimension at most one. -/
theorem veroneseSurface_linearSpace (W : Submodule k (Vec k 6))
    (subset : ∀ x∈W,∃ a b c : k,x=![a^2,a*b,a*c,b^2,b*c,c^2]) : finrank k W≤1 := by
  by_cases zero : W=⊥
  · rw [zero,finrank_bot];decide
  obtain ⟨x,hx,nz⟩ := (Submodule.ne_bot_iff _).mp zero
  obtain ⟨a,b,c,eq⟩ := subset x hx
  let u : Vec k 3 := ![a,b,c]
  have rep : x=squarePoint u := eq
  have nu : u≠0 := by
    intro h
    apply nz
    rw [rep,h]
    ext i;fin_cases i <;> simp [squarePoint]
  have sub : W≤k ∙ x := by
    intro y hy
    obtain ⟨e,f,g,v⟩ := subset y hy
    obtain ⟨e',f',g',s⟩ := subset (x+y) (W.add_mem hx hy)
    let t : Vec k 3 := ![e,f,g]
    have yt : y=squarePoint t := v
    rw [rep,yt]
    apply squarePoint_commonRay u t ![e',f',g'] _ nu
    rwa [←rep,←yt]
  exact (Submodule.finrank_mono sub).trans_eq (finrank_span_singleton nz)

/-- An intrinsic dimension bound for every linear subspace in a
Veronese cone, allowing an arbitrary vertex and ambient linear frame. -/
theorem veroneseCone_linearSpace [IsAlgClosed k] {S : Set (Vec k n)} (model : veroneseCone S)
    (dim : affineDim S=↑(d+1)) (W : Submodule k (Vec k n)) (sub : (W : Set (Vec k n))⊆S) :
    finrank k W+1≤d := by
  obtain ⟨v,L,chart⟩ := model
  let R := (LinearMap.snd k (Vec k v) (Vec k 6)).comp L.toLinearMap
  let U := W.map R
  have bound : finrank k U≤1 := by
    apply veroneseSurface_linearSpace
    rintro _ ⟨x,hx,rfl⟩
    exact (Set.ext_iff.mp chart x).mp (sub hx)
  let J := R.comp W.subtype
  have image : J.range=U := by
    rw [show J=R.comp W.subtype from rfl,LinearMap.range_comp,Submodule.range_subtype]
  have small : finrank k J.ker≤v := by
    let A := ((LinearMap.fst k (Vec k v) (Vec k 6)).comp L.toLinearMap).comp (W.subtype.comp J.ker.subtype)
    have inj : Function.Injective A := by
      intro z w eq
      apply Subtype.ext
      apply Subtype.ext
      apply L.injective
      exact Prod.ext (show (L z.val.val).1=(L w.val.val).1 from eq)
        ((show (L z.val.val).2=0 from z.property).trans (show (L w.val.val).2=0 from w.property).symm)
    simpa only [finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective inj
  have total := J.finrank_range_add_finrank_ker
  rw [image] at total
  let N : Vec k 6 →ₗ[k] Vec k 3 := LinearMap.funLeft k k ![(0 : Fin 6),3,5]
  let T := (splitEndpointCoordinates k v 3).symm.toLinearMap.comp
    (((LinearMap.id : Vec k v →ₗ[k] Vec k v).prodMap N).comp L.toLinearMap)
  have onto : T '' S=Set.univ := by
    apply Set.eq_univ_of_forall
    intro w
    let z := splitEndpointCoordinates k v 3 w
    choose t ht using fun i : Fin 3 ↦ IsAlgClosed.exists_pow_nat_eq (z.2 i) (by decide : 0<2)
    let x := L.symm (z.1,squarePoint t)
    have frame : L x=(z.1,squarePoint t) := L.apply_symm_apply _
    refine ⟨x,(Set.ext_iff.mp chart x).mpr ⟨t 0,t 1,t 2,by rw [frame];rfl⟩,?_⟩
    apply (splitEndpointCoordinates k v 3).injective
    change (splitEndpointCoordinates k v 3) ((splitEndpointCoordinates k v 3).symm ((L x).1,N (L x).2))=z
    rw [LinearEquiv.apply_symm_apply,frame]
    refine Prod.ext rfl (funext fun i ↦ ?_)
    fin_cases i <;> exact ht _
  have lower := linearImage_affineDim_le T S
  rw [onto,affineDim_univ,dim] at lower
  have ar : v+3≤d+1 := by exact_mod_cast lower
  omega

end DimensionGrowth
