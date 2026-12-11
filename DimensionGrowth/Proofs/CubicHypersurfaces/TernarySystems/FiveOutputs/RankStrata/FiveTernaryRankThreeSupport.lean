/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryRankThreeGeometry
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernaryExceptionalSupport
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagRankThree

/-! The cubic value and displacement pairing on high full fibres
of an invertible-centre five-output projection. Their simultaneous
vanishing has codimension six in the sixteen original parameters. -/

@[expose] public noncomputable section
open MvPolynomial Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k]

def fiveRankThreeFullStratum (M : NormalForms k 3 5) (d : ℕ) : Set (Vec k (3+5)) :=
  {y | let S := fullEndpointFiber M (front y) (back y); S.Nonempty ∧ affineDim S=d}

theorem fiveRankThreeFullStratum_complexity (d : ℕ) :
    ∃ b, ∀ (k : Type) [Field k] [IsAlgClosed k] (M : NormalForms k 3 5), complexity (fiveRankThreeFullStratum M d) b := by
  obtain ⟨b,strata⟩ := fibreDimensionStratum_complexity (3+5) (3+2) ((3+5)+(3+2)+(5+5)+1) d
  refine ⟨b,?_⟩
  intro k _ _ M
  simpa only [fiveRankThreeFullStratum,fullEndpointFamily_fibre] using strata k _ (fullEndpointFamily_complexity M)

def fiveRankThreeExceptional (M : NormalForms k 3 5) : Set (Vec k (8+8)) :=
  {z | let y : Vec k (3+5) := back z; let x : Vec k (5+3) := front z
       y∈fiveRankThreeFullStratum M 2 ∧ dot (front x) (M.mapValue (front y))+eval (front y) M.residual=0 ∧
         dot (front x) (back y : Vec k 5)+dot (back x) (front y : Vec k 3)=0}

omit [IsAlgClosed k] in
theorem fiveRankThreeExceptional_mem (M : NormalForms k 3 5) (x : Vec k (5+3)) (y : Vec k (3+5)) :
    Fin.append x y∈fiveRankThreeExceptional M ↔ y∈fiveRankThreeFullStratum M 2 ∧
      dot (front x) (M.mapValue (front y))+eval (front y) M.residual=0 ∧
      dot (front x) (back y : Vec k 5)+dot (back x) (front y : Vec k 3)=0 := by
  simp only [fiveRankThreeExceptional,Set.mem_ofPred_eq,head_append,tail_append]

/-- The two additional equations on the high endpoint stratum have
degrees at most three and two. The complexity is uniform in the frame. -/
theorem fiveRankThreeExceptional_complexity : ∃ b, ∀ (k : Type) [Field k] [IsAlgClosed k]
    (M : NormalForms k 3 5), complexity (fiveRankThreeExceptional M) b := by
  obtain ⟨t,ct⟩ := fiveRankThreeFullStratum_complexity 2
  refine ⟨(16+t)+20+(16+t)*20,fun k _ _ M ↦ ?_⟩
  let L := LinearMap.funLeft k k (Fin.natAdd 8 : Fin 8 → Fin 16)
  let c (i : Fin 5) := (i.castAdd 3).castAdd 8
  let w (i : Fin 3) := (i.natAdd 5).castAdd 8
  let p (i : Fin 3) := (i.castAdd 5).natAdd 8
  let v (i : Fin 5) := (i.natAdd 3).natAdd 8
  let A : Poly k 16 := (∑ i, X (c i)*rename p (M.outputs i))+rename p M.residual
  let B : Poly k 16 := (∑ i, X (c i)*X (v i)) + ∑ i, X (w i)*X (p i)
  let D : Chart k 16 := ⟨[A,B],[]⟩
  have degrees (s : ℕ) (f g : Fin s → Fin 16) : (∑ i, (X (f i)*X (g i) : Poly k 16)).totalDegree≤3 :=
    totalDegree_finsetSum_le (fun i _ ↦ (totalDegree_mul ..).trans (by simp))
  have bounded : D.bounded 3 := by
    refine ⟨by simp [D],?_⟩
    intro f wheref
    rcases (show f=A ∨ f=B by simpa [D] using wheref) with rfl | rfl
    · apply (totalDegree_add ..).trans (max_le _ _)
      · apply totalDegree_finsetSum_le
        intro i _
        apply (totalDegree_mul ..).trans
        have h := (totalDegree_rename_le p (M.outputs i)).trans (M.quadratic i).totalDegree_le
        rw [totalDegree_X]; omega
      · exact (totalDegree_rename_le ..).trans M.cubic.totalDegree_le
    · exact (totalDegree_add ..).trans (max_le (degrees 5 c v) (degrees 3 w p))
  have caps : complexity D.carrier 20 := Chart.complexity_carrier bounded
  have eq : fiveRankThreeExceptional M=L ⁻¹' fiveRankThreeFullStratum M 2 ∩ D.carrier := by
    ext z
    change _ ↔ back z∈fiveRankThreeFullStratum M 2 ∧ z∈D.carrier
    simp only [fiveRankThreeExceptional,Set.mem_ofPred_eq,D,Chart.carrier,List.forall_mem_cons,List.not_mem_nil,
      false_implies,implies_true,and_true,A,B,map_add,map_sum,map_mul,eval_X,eval_rename]
    rfl
  exact eq ▸ (complexity_linearPullback L (ct k M)).inter caps

/-- On the zero-displacement axis a nonempty fibre already puts the
output in the closed three-dimensional square cone. -/
theorem fiveRankThree_zeroDisplacement_parameters (M : NormalForms k 3 5) (free : M.base=∅) :
    dimAtMost {y : Vec k (3+5) | front y=0 ∧ (fullEndpointFiber M (front y) (back y)).Nonempty} 3 := by
  let S := Set.range M.mapValue
  let P : Fin (3+5) → Poly k (5+0) := Fin.append (fun _ ↦ 0) (fun i ↦ X (i.castAdd 0))
  obtain ⟨cone,dim⟩ := M.baseFree_imageCone free
  apply dimAtMost_subset (T:=parametrizedImage S P)
  · rintro y ⟨zero,z,hz⟩
    let b := back (m:=3) z 0
    let r := back (m:=3) z 1
    have eq : b • M.mapValue (front z)+r • M.mapValue (front z+front y)= -(back y : Vec k 5) := hz.2
    rw [zero,add_zero,←add_smul] at eq
    have inside : back y∈S := by
      rw [show (back y : Vec k 5)= -(b+r) • M.mapValue (front z) by rw [neg_smul,eq,neg_neg]]
      exact cone.2 _ _ ⟨front z,rfl⟩
    refine ⟨back y,inside,Fin.elim0,funext fun i ↦ ?_⟩
    cases i using Fin.addCases with
    | left i =>
      change eval _ (P (i.castAdd 5))=front y i
      rw [show P (i.castAdd 5)=0 from Fin.append_left ..,map_zero,zero,Pi.zero_apply]
    | right i => simp [P,back]
  · apply dimAtMost_of_affineDim_le
    exact (parametrizedImage_dimension S P).trans (by simpa [S] using dim.le)

/-- In the sixteen adapted parameters the simultaneous vanishing of the
cubic and the displacement-frequency pairing on two-dimensional fibres
has codimension at least six. On the zero-displacement axis the base
drops to dimension three and only one hyperplane condition is needed. -/
theorem fiveRankThreeExceptional_dimension (M : NormalForms k 3 5) (centre : ternaryFullRankCentre M) (two : (2:k)≠0) :
    dimAtMost (fiveRankThreeExceptional M) 10 := by
  have free := fiveTernary_rankThree_free M centre
  obtain ⟨_,alignment,high⟩ := fiveTernary_rankThree_fullGeometry M centre two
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
    have frame := (fiveRankThreeExceptional_mem M x y).mp hx.1
    obtain ⟨a,aligned⟩ := alignment p v nz frame.1.2.ge
    let r := eval p M.residual
    let C := affineFace (M.mapValue p) (-r)
    let W := affineFace p (a*r)
    apply dimAtMost_subset (T:=(C.product W).carrier) _ (C.product_dimension W
      (affineFace_dimension _ _ (fun van ↦ nz (M.baseFree_zeroFibre free ▸ (show p∈M.fiber 0 from van) : p∈({0}:Set _)))) (affineFace_dimension _ _ nz))
    intro u hu
    obtain ⟨_,cubic,pair⟩ := (fiveRankThreeExceptional_mem M u y).mp hu.1
    change dot (front (m:=5) (n:=3) u) (M.mapValue p)+r=0 at cubic
    change dot (front (m:=5) (n:=3) u) v+dot (back (m:=5) (n:=3) u) p=0 at pair
    rw [aligned] at pair
    change front (m:=5) (n:=3) u ⬝ᵥ a • M.mapValue p+dot (back (m:=5) (n:=3) u) p=0 at pair
    rw [dotProduct_smul] at pair
    change a*dot (front (m:=5) (n:=3) u) (M.mapValue p)+dot (back (m:=5) (n:=3) u) p=0 at pair
    apply (C.product_mem W u).mpr
    exact ⟨(affineFace_mem _ _ _).mpr (add_eq_zero_iff_eq_neg.mp cubic),
      (affineFace_mem _ _ _).mpr (by change dot (back (m:=5) (n:=3) u) p=a*r; linear_combination pair-a*cubic)⟩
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

end DimensionGrowth
