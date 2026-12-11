/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryRankTwoCoordinates
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryRankThreeSupport
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryRankThreeGeometry
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernaryExceptionalSupport
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagRankThree
import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffineCylinderCoordinates
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricCard
import Mathlib.LinearAlgebra.Matrix.Dual

/-! The full fibres of every five-output base-point-free projection.
When p is nonzero, the cubic and the displacement pairing impose two
independent affine-linear equations on the twist, also at nonradial
frequencies in the distinguished plane of a rank-two centre. -/

public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- A projective Veronese square cannot equal a multiple of a rank-two matrix. -/
theorem fiveTernary_rankTwo_free (M : NormalForms k 3 5) (centre : ternaryProjectionRank 2 M) : M.base=∅ := by
  obtain ⟨L,c,_,ker,values,rank⟩ := centre
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  have mem : sixTernarySquare y.rep∈L.ker := (values y.rep).trans hy
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (ker ▸ mem)
  have mat := congrArg sixTernarySymmetric hs
  rw [map_smul,sixTernarySymmetric_square] at mat
  by_cases z : s=0
  · rw [z,zero_smul] at mat
    apply y.rep_ne_zero
    funext i
    have sq : y.rep i*y.rep i=0 := (congrFun (congrFun mat i) i).symm
    exact (mul_eq_zero.mp sq).elim id id
  · have low := rank_vecMulVec_le y.rep y.rep
    rw [←mat,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero z),rank] at low
    omega

variable [IsAlgClosed k]

/-- The full positive endpoint incidence only adds radial frequencies to
the twice-masked high stratum of a base-point-free projection. -/
theorem fiveTernary_baseFree_fullGeometry (M : NormalForms k 3 5) (free : M.base=∅) (two : (2:k)≠0) :
    (∀ p v,dimAtMost (fullEndpointFiber M p v) 2) ∧
    dimAtMost {y : Vec k (3+5) | 2≤affineDim (fullEndpointFiber M (front y) (back y))} 4 := by
  refine ⟨fun p v ↦ quadraticEndpointEquation_dimension M p v (d:=0)
    (fun y ↦ affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite (M.baseFree_fibre_finite free y)))
    _ (fun _ h ↦ ⟨h.2,right_ne_zero_of_mul h.1⟩),?_⟩
  have d : dimAtMost {z : Vec k (3+5) | 2≤affineDim (twoEndpointFiber M (front z) (back z))} 4 := by
    rcases fiveTernary_baseFree_codimension M two free with empty|⟨_,bound⟩
    · exact Or.inl empty
    exact dimAtMost_of_affineDim_le _ bound
  apply dimAtMost_subset _ (dimAtMost_union (ternaryEndpoint_proportional_dimension M) d)
  intro z h
  by_cases radial : ∃ a : k,back z=a • M.mapValue (front z)
  · exact Or.inl radial
  apply Or.inr
  change 2≤affineDim (twoEndpointFiber M (front z) (back z))
  rw [←full_eq_two_offRadial M free _ _ radial]
  exact h

theorem fiveTernary_rankTwo_fullGeometry (M : NormalForms k 3 5) (rank : ternaryProjectionRank 2 M) (two : (2:k)≠0) :
    (∀ p v,dimAtMost (fullEndpointFiber M p v) 2) ∧
    dimAtMost {y : Vec k (3+5) | 2≤affineDim (fullEndpointFiber M (front y) (back y))} 4 :=
  fiveTernary_baseFree_fullGeometry M (fiveTernary_rankTwo_free M rank) two

private theorem twoTwistFaces (p : Vec k 3) (Q v : Vec k 5) (a : k) (np : p≠0) (nQ : Q≠0) :
    dimAtMost {x : Vec k (5+3) | dot (front x) Q=a ∧ dot (front x) v+dot (back x) p=0} 6 := by
  let H := LinearMap.funLeft k k (Fin.castAdd 3 : Fin 5 → Fin 8)
  let T := LinearMap.funLeft k k (Fin.natAdd 5 : Fin 3 → Fin 8)
  let f := (dotProductEquiv k (Fin 5) Q).comp H
  let g := (dotProductEquiv k (Fin 5) v).comp H+(dotProductEquiv k (Fin 3) p).comp T
  let L := LinearMap.pi ![f,g]
  have read (x : Vec k (5+3)) : L x=![dot (front x) Q,dot (front x) v+dot (back x) p] := by
    funext i
    rcases (show ∀ j : Fin 2,j=0 ∨ j=1 by decide) i with rfl|rfl
    · exact dotProduct_comm Q _
    · exact congrArg₂ (·+·) (dotProduct_comm v _) (dotProduct_comm p _)
  have solution {n : ℕ} (u : Vec k n) (nu : u≠0) (b : k) : ∃ z,dot z u=b := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp nu
    exact ⟨Pi.single j (b/u j),(single_dotProduct ..).trans (div_mul_cancel₀ _ hj)⟩
  have sur : Function.Surjective L := by
    intro y
    obtain ⟨u,hu⟩ := solution Q nQ (y 0)
    obtain ⟨w,hw⟩ := solution p np (y 1-dot u v)
    refine ⟨Fin.append u w,?_⟩
    rw [read,head_append,tail_append,hu,hw,add_sub_cancel]
    ext i; fin_cases i <;> rfl
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  let pt : Vec k 2 := ![a,0]
  have mono : {x : Vec k (5+3) | dot (front x) Q=a ∧ dot (front x) v+dot (back x) p=0}⊆L ⁻¹' {pt} := by
    rintro x ⟨h₁,h₂⟩
    show L x=pt
    rw [read,h₁,h₂]
  apply dimAtMost_subset mono (dimAtMost_of_affineDim_le _ ?_)
  rw [affineDim_surjection_preimage L sur,show finrank k L.ker=6 by omega]
  have small : affineDim ({pt} : Set (Vec k 2))≤0 := affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite (Set.finite_singleton pt))
  simpa using (add_le_add_left small (6:WithBot ℕ∞))

/-- The two simultaneous phase zeros on the full high-fibre support
have codimension at least six for every base-point-free projection. -/
theorem fiveTernary_baseFreeExceptional_dimension (M : NormalForms k 3 5) (free : M.base=∅) (two : (2:k)≠0) :
    dimAtMost (fiveRankThreeExceptional M) 10 := by
  have high := (fiveTernary_baseFree_fullGeometry M free two).2
  let Z := fiveRankThreeExceptional M
  let P : Vec k 16 →ₗ[k] Vec k 3 := LinearMap.funLeft k k (fun i : Fin 3 ↦ (i.castAdd 5).natAdd 8)
  let V : Vec k 16 →ₗ[k] Vec k 5 := LinearMap.funLeft k k (fun i : Fin 5 ↦ (i.natAdd 3).natAdd 8)
  let T : Vec k 16 →ₗ[k] Vec k 8 := LinearMap.funLeft k k (Fin.natAdd 8)
  let A := Z ∩ (P.ker : Set _)ᶜ
  let B := (Z ∩ (P.ker : Set _)) ∩ (V.ker : Set _)ᶜ
  let D := (T.ker : Set (Vec k 16))
  obtain ⟨_,cz⟩ := fiveRankThreeExceptional_complexity
  obtain ⟨b,cp⟩ := linearKernel_constructible P
  obtain ⟨d,cv⟩ := linearKernel_constructible V
  obtain ⟨_,np⟩ := constructibleComplement_bound 16 b
  obtain ⟨_,nv⟩ := constructibleComplement_bound 16 d
  have ca := (cz k M).inter (np k _ cp)
  have cb := ((cz k M).inter cp).inter (nv k _ cv)
  have propP (x : Vec k 8) (y : Vec k (3+5)) : P (Fin.append x y)=front y := by
    funext i; exact Fin.append_right x y _
  have propV (x : Vec k 8) (y : Vec k (3+5)) : V (Fin.append x y)=back y := by
    funext i; exact Fin.append_right x y _
  have da : dimAtMost A 10 := by
    apply incidence_dimension_over_tail A ⟨_,ca⟩ _ high (e:=6)
    · intro z hz
      exact hz.1.1.2.ge
    intro y
    let p : Vec k 3 := front (n:=5) y
    let v : Vec k 5 := back (m:=3) y
    rcases (Set.eq_empty_or_nonempty {x : Vec k 8 | Fin.append x y∈A}) with emp | ⟨x,hx⟩
    · exact Or.inl emp
    have nz : p≠0 := fun eq ↦ hx.2 (show P (Fin.append x y)=0 from (propP x y).trans eq)
    have nQ : M.mapValue p≠0 := fun van ↦ nz (M.baseFree_zeroFibre free ▸ (show p∈M.fiber 0 from van) : p∈({0}:Set _))
    apply dimAtMost_subset _ (twoTwistFaces p (M.mapValue p) v (-eval p M.residual) nz nQ)
    intro u hu
    obtain ⟨_,cubic,pair⟩ := (fiveRankThreeExceptional_mem M u y).mp hu.1
    exact ⟨add_eq_zero_iff_eq_neg.mp cubic,pair⟩
  have db : dimAtMost B 10 := by
    apply incidence_dimension_over_tail B ⟨_,cb⟩ _ (fiveRankThree_zeroDisplacement_parameters M free) (e:=7)
    · intro z hz
      exact ⟨hz.1.2,hz.1.1.1.1⟩
    intro y
    let p : Vec k 3 := front (n:=5) y
    let v : Vec k 5 := back (m:=3) y
    rcases (Set.eq_empty_or_nonempty {x : Vec k 8 | Fin.append x y∈B}) with emp | ⟨x,hx⟩
    · exact Or.inl emp
    have zero : p=0 := (propP x y).symm.trans hx.1.2
    have nz : v≠0 := fun eq ↦ hx.2 (show V (Fin.append x y)=0 from (propV x y).trans eq)
    let C := affineFace v 0
    let W : Chart k 3 := ⟨[],[]⟩
    have wd : dimAtMost W.carrier 3 := dimAtMost_of_affineDim_le _
      ((affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ _))
    apply dimAtMost_subset (T:=(C.product W).carrier) _ (C.product_dimension W (affineFace_dimension _ _ nz) wd)
    intro u hu
    have pair := ((fiveRankThreeExceptional_mem M u y).mp hu.1.1).2.2
    change dot (front (m:=5) (n:=3) u) v+dot (back (m:=5) (n:=3) u) p=0 at pair
    rw [zero,show dot (back (m:=5) (n:=3) u) (0:Vec k 3)=0 from dotProduct_zero _,add_zero] at pair
    exact (C.product_mem W u).mpr ⟨(affineFace_mem _ _ _).mpr pair,by simp [W,Chart.carrier]⟩
  have dd : dimAtMost D 10 := by
    have onto : Function.Surjective T := fun y ↦ ⟨Fin.append (0:Vec k 8) y,tail_append _ _⟩
    have rank := T.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at rank
    exact Or.inr ⟨_,subspace_affineDim T.ker,by exact_mod_cast (show Module.finrank k T.ker≤10 by omega)⟩
  apply dimAtMost_subset _ (dimAtMost_union (dimAtMost_union da db) dd)
  intro z hz
  by_cases p : P z=0
  · by_cases v : V z=0
    · right
      change (back z : Vec k (3+5))=0
      funext i
      cases i using Fin.addCases with
      | left i => exact congrFun p i
      | right i => exact congrFun v i
    · exact Or.inl (Or.inr ⟨⟨hz,p⟩,v⟩)
  · exact Or.inl (Or.inl ⟨hz,p⟩)

theorem fiveTernary_rankTwoExceptional_dimension (M : NormalForms k 3 5) (rank : ternaryProjectionRank 2 M) (two : (2:k)≠0) :
    dimAtMost (fiveRankThreeExceptional M) 10 :=
  fiveTernary_baseFreeExceptional_dimension M (fiveTernary_rankTwo_free M rank) two

end DimensionGrowth

