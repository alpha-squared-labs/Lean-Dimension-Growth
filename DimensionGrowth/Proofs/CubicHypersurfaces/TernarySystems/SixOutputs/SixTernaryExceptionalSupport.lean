/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernaryFullEndpoints
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagRankThree
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.QuadraticEndpointFreePhase

/-! The support of the largest nonopposite term for six ternary outputs.
The parameters are ordered as (c,w) followed by (p,v), so the last
block is exactly the base of the full quadratic endpoint incidence. -/

@[expose] public noncomputable section
open MvPolynomial Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k]

def sixTernaryFullStratum (M : NormalForms k 3 6) (d : ℕ) : Set (Vec k (3+6)) :=
  {y | let S := fullEndpointFiber M (front y) (back y); S.Nonempty ∧ affineDim S=d}

theorem sixTernaryFullStratum_complexity (d : ℕ) :
    ∃ b, ∀ (k : Type) [Field k] [IsAlgClosed k] (M : NormalForms k 3 6), complexity (sixTernaryFullStratum M d) b := by
  obtain ⟨b,strata⟩ := fibreDimensionStratum_complexity (3+6) (3+2) ((3+6)+(3+2)+(6+5)+1) d
  refine ⟨b,?_⟩
  intro k _ _ M
  simpa only [sixTernaryFullStratum,fullEndpointFamily_fibre] using strata k _ (fullEndpointFamily_complexity M)

def sixTernaryExceptional (M : NormalForms k 3 6) : Set (Vec k (9+9)) :=
  {z | let y : Vec k (3+6) := back z; let x : Vec k (6+3) := front z
       y∈sixTernaryFullStratum M 2 ∧ dot (front x) (M.mapValue (front y))+eval (front y) M.residual=0 ∧
         dot (front x) (back y : Vec k 6)+dot (back x) (front y : Vec k 3)=0}

omit [Field k] [IsAlgClosed k] in
private theorem head_append {m n : ℕ} (x : Vec k m) (y : Vec k n) : front (Fin.append x y)=x :=
  funext (Fin.append_left x y)

omit [Field k] [IsAlgClosed k] in
private theorem tail_append {m n : ℕ} (x : Vec k m) (y : Vec k n) : back (Fin.append x y)=y :=
  funext (Fin.append_right x y)

omit [IsAlgClosed k] in
theorem sixTernaryExceptional_mem (M : NormalForms k 3 6) (x : Vec k (6+3)) (y : Vec k (3+6)) :
    Fin.append x y∈sixTernaryExceptional M ↔ y∈sixTernaryFullStratum M 2 ∧
      dot (front x) (M.mapValue (front y))+eval (front y) M.residual=0 ∧
      dot (front x) (back y : Vec k 6)+dot (back x) (front y : Vec k 3)=0 := by
  simp only [sixTernaryExceptional,Set.mem_ofPred_eq,head_append,tail_append]

/-- The two additional equations on the high endpoint stratum have
degrees at most three and two. The complexity is uniform in the frame. -/
theorem sixTernaryExceptional_complexity : ∃ b, ∀ (k : Type) [Field k] [IsAlgClosed k]
    (M : NormalForms k 3 6), complexity (sixTernaryExceptional M) b := by
  obtain ⟨t,ct⟩ := sixTernaryFullStratum_complexity 2
  refine ⟨(18+t)+22+(18+t)*22,fun k _ _ M ↦ ?_⟩
  let L := LinearMap.funLeft k k (Fin.natAdd 9 : Fin 9 → Fin 18)
  let c (i : Fin 6) := (i.castAdd 3).castAdd 9
  let w (i : Fin 3) := (i.natAdd 6).castAdd 9
  let p (i : Fin 3) := (i.castAdd 6).natAdd 9
  let v (i : Fin 6) := (i.natAdd 3).natAdd 9
  let A : Poly k 18 := (∑ i, X (c i)*rename p (M.outputs i))+rename p M.residual
  let B : Poly k 18 := (∑ i, X (c i)*X (v i)) + ∑ i, X (w i)*X (p i)
  let D : Chart k 18 := ⟨[A,B],[]⟩
  have degrees (s : ℕ) (f g : Fin s → Fin 18) : (∑ i, (X (f i)*X (g i) : Poly k 18)).totalDegree≤3 :=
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
    · exact (totalDegree_add ..).trans (max_le (degrees 6 c v) (degrees 3 w p))
  have caps : complexity D.carrier 22 := Chart.complexity_carrier bounded
  have eq : sixTernaryExceptional M=L ⁻¹' sixTernaryFullStratum M 2 ∩ D.carrier := by
    ext z
    change _ ↔ back z∈sixTernaryFullStratum M 2 ∧ z∈D.carrier
    simp only [sixTernaryExceptional,Set.mem_ofPred_eq,D,Chart.carrier,List.forall_mem_cons,List.not_mem_nil,
      false_implies,implies_true,and_true,A,B,map_add,map_sum,map_mul,eval_X,eval_rename]
    rfl
  exact eq ▸ (complexity_linearPullback L (ct k M)).inter caps

/-- On the zero-displacement axis a nonempty fibre already puts the
output in the closed three-dimensional square cone. -/
theorem sixTernary_zeroDisplacement_parameters (M : NormalForms k 3 6) :
    dimAtMost {y : Vec k (3+6) | front y=0 ∧ (fullEndpointFiber M (front y) (back y)).Nonempty} 3 := by
  let S := Set.range M.mapValue
  let P : Fin (3+6) → Poly k (6+0) := Fin.append (fun _ ↦ 0) (fun i ↦ X (i.castAdd 0))
  obtain ⟨cone,dim⟩ := M.baseFree_imageCone (sixTernary_base_empty M)
  apply dimAtMost_subset (T:=parametrizedImage S P)
  · rintro y ⟨zero,z,hz⟩
    let b := back (m:=3) z 0
    let r := back (m:=3) z 1
    have eq : b • M.mapValue (front z)+r • M.mapValue (front z+front y)= -(back y : Vec k 6) := hz.2
    rw [zero,add_zero,←add_smul] at eq
    have inside : back y∈S := by
      rw [show (back y : Vec k 6)= -(b+r) • M.mapValue (front z) by rw [neg_smul,eq,neg_neg]]
      exact cone.2 _ _ ⟨front z,rfl⟩
    refine ⟨back y,inside,Fin.elim0,funext fun i ↦ ?_⟩
    cases i using Fin.addCases with
    | left i =>
      change eval _ (P (i.castAdd 6))=front y i
      rw [show P (i.castAdd 6)=0 from Fin.append_left ..,map_zero,zero,Pi.zero_apply]
    | right i => simp [P,back]
  · apply dimAtMost_of_affineDim_le
    exact (parametrizedImage_dimension S P).trans (by simpa [S] using dim.le)

private def affineFace {n : ℕ} (g : Vec k n) (a : k) : Chart k n := ⟨[linForm g-C a],[]⟩

omit [IsAlgClosed k] in
private theorem affineFace_mem {n : ℕ} (g : Vec k n) (a : k) (x : Vec k n) :
    x∈(affineFace g a).carrier ↔ dot x g=a := by
  simp [affineFace,Chart.carrier,linForm,dot,mul_comm,sub_eq_zero]

private theorem affineFace_dimension {d : ℕ} (g : Vec k (d+1)) (a : k) (ng : g≠0) :
    dimAtMost (affineFace g a).carrier d := by
  have nz : linForm g-C a≠0 := by
    intro eq
    have law (x : Vec k (d+1)) : dot x g=a := (affineFace_mem g a x).mp (by simp [affineFace,Chart.carrier,eq])
    have zero : a=0 := (law 0).symm.trans (zero_dotProduct _)
    apply ng
    funext i
    have atAxis : Pi.single i (1:k) ⬝ᵥ g=a := law (Pi.single i 1)
    rwa [single_one_dotProduct,zero] at atAxis
  simpa [affineFace,Chart.carrier] using hypersurface_dimAtMost nz

/-- In the eighteen adapted parameters the simultaneous vanishing of the
cubic and the displacement-frequency pairing on two-dimensional fibres
has codimension at least seven. On the zero-displacement axis the base
drops to dimension three and only one hyperplane condition is needed. -/
theorem sixTernaryExceptional_dimension (M : NormalForms k 3 6) :
    dimAtMost (sixTernaryExceptional M) 11 := by
  let Z := sixTernaryExceptional M
  let P : Vec k 18 →ₗ[k] Vec k 3 := LinearMap.funLeft k k (fun i : Fin 3 ↦ (i.castAdd 6).natAdd 9)
  let V : Vec k 18 →ₗ[k] Vec k 6 := LinearMap.funLeft k k (fun i : Fin 6 ↦ (i.natAdd 3).natAdd 9)
  let T : Vec k 18 →ₗ[k] Vec k 9 := LinearMap.funLeft k k (Fin.natAdd 9)
  let A := Z ∩ (P.ker : Set _)ᶜ
  let B := (Z ∩ (P.ker : Set _)) ∩ (V.ker : Set _)ᶜ
  let D := (T.ker : Set (Vec k 18))
  obtain ⟨_,cz⟩ := sixTernaryExceptional_complexity
  obtain ⟨b,cp⟩ := linearKernel_constructible P
  obtain ⟨d,cv⟩ := linearKernel_constructible V
  obtain ⟨_,np⟩ := constructibleComplement_bound 18 b
  obtain ⟨_,nv⟩ := constructibleComplement_bound 18 d
  have ca := (cz k M).inter (np k _ cp)
  have cb := ((cz k M).inter cp).inter (nv k _ cv)
  have propP (x : Vec k 9) (y : Vec k (3+6)) : P (Fin.append x y)=front y := by
    funext i; exact Fin.append_right x y _
  have propV (x : Vec k 9) (y : Vec k (3+6)) : V (Fin.append x y)=back y := by
    funext i; exact Fin.append_right x y _
  have da : dimAtMost A 11 := by
    apply incidence_dimension_over_tail A ⟨_,ca⟩ _ (sixTernary_fullEndpoint_high M).2 (e:=7)
    · intro z hz
      exact hz.1.1.2.ge
    intro y
    let p : Vec k 3 := front (n:=6) y
    let v : Vec k 6 := back (m:=3) y
    rcases (Set.eq_empty_or_nonempty {x : Vec k 9 | Fin.append x y∈A}) with emp | ⟨x,hx⟩
    · exact Or.inl emp
    have nz : p≠0 := fun eq ↦ hx.2 (show P (Fin.append x y)=0 from (propP x y).trans eq)
    have frame := (sixTernaryExceptional_mem M x y).mp hx.1
    obtain ⟨a,aligned⟩ := (sixTernary_fullEndpoint_high M).1 p v nz frame.1.2.ge
    let r := eval p M.residual
    let C := affineFace (M.mapValue p) (-r)
    let W := affineFace p (a*r)
    apply dimAtMost_subset (T:=(C.product W).carrier) _ (C.product_dimension W
      (affineFace_dimension _ _ (fun zero ↦ nz ((sixTernary_mapValue_zero M p).mp zero))) (affineFace_dimension _ _ nz))
    intro u hu
    obtain ⟨_,cubic,pair⟩ := (sixTernaryExceptional_mem M u y).mp hu.1
    change dot (front (m:=6) (n:=3) u) (M.mapValue p)+r=0 at cubic
    change dot (front (m:=6) (n:=3) u) v+dot (back (m:=6) (n:=3) u) p=0 at pair
    rw [aligned] at pair
    change front (m:=6) (n:=3) u ⬝ᵥ a • M.mapValue p+dot (back (m:=6) (n:=3) u) p=0 at pair
    rw [dotProduct_smul] at pair
    change a*dot (front (m:=6) (n:=3) u) (M.mapValue p)+dot (back (m:=6) (n:=3) u) p=0 at pair
    apply (C.product_mem W u).mpr
    exact ⟨(affineFace_mem _ _ _).mpr (add_eq_zero_iff_eq_neg.mp cubic),
      (affineFace_mem _ _ _).mpr (by change dot (back (m:=6) (n:=3) u) p=a*r; linear_combination pair-a*cubic)⟩
  have db : dimAtMost B 11 := by
    apply incidence_dimension_over_tail B ⟨_,cb⟩ _ (sixTernary_zeroDisplacement_parameters M) (e:=8)
    · intro z hz
      exact ⟨hz.1.2,hz.1.1.1.1⟩
    intro y
    let p : Vec k 3 := front (n:=6) y
    let v : Vec k 6 := back (m:=3) y
    rcases (Set.eq_empty_or_nonempty {x : Vec k 9 | Fin.append x y∈B}) with emp | ⟨x,hx⟩
    · exact Or.inl emp
    have zero : p=0 := (propP x y).symm.trans hx.1.2
    have nz : v≠0 := fun eq ↦ hx.2 (show V (Fin.append x y)=0 from (propV x y).trans eq)
    let C := affineFace v 0
    let W : Chart k 3 := ⟨[],[]⟩
    have wd : dimAtMost W.carrier 3 := dimAtMost_of_affineDim_le _
      ((affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ _))
    apply dimAtMost_subset (T:=(C.product W).carrier) _ (C.product_dimension W (affineFace_dimension _ _ nz) wd)
    intro u hu
    have pair := ((sixTernaryExceptional_mem M u y).mp hu.1.1).2.2
    change dot (front (m:=6) (n:=3) u) v+dot (back (m:=6) (n:=3) u) p=0 at pair
    rw [zero,show dot (back (m:=6) (n:=3) u) (0:Vec k 3)=0 from dotProduct_zero _,add_zero] at pair
    exact (C.product_mem W u).mpr ⟨(affineFace_mem _ _ _).mpr pair,by simp [W,Chart.carrier]⟩
  have dd : dimAtMost D 11 := by
    have onto : Function.Surjective T := fun y ↦ ⟨Fin.append (0:Vec k 9) y,tail_append _ _⟩
    have rank := T.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at rank
    exact Or.inr ⟨_,subspace_affineDim T.ker,by exact_mod_cast (show Module.finrank k T.ker≤11 by omega)⟩
  apply dimAtMost_subset _ (dimAtMost_union (dimAtMost_union da db) dd)
  intro z hz
  by_cases p : P z=0
  · by_cases v : V z=0
    · right
      change (back z : Vec k (3+6))=0
      funext i
      cases i using Fin.addCases with
      | left i => exact congrFun p i
      | right i => exact congrFun v i
    · exact Or.inl (Or.inr ⟨⟨hz,p⟩,v⟩)
  · exact Or.inl (Or.inl ⟨hz,p⟩)

end DimensionGrowth
