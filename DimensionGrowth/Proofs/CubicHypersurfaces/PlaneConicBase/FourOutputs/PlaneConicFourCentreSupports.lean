/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourCentreDimensions
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient

/-! The three supports for a centre on the marked plane. One scalar and
one axis coefficient give the ordinary support. The special conic level
removes the axis coefficient. When the scale is free, the displacement
and the output frequency each lie on a prescribed line. -/
public noncomputable section
open Module Matrix MvPolynomial Submodule
namespace DimensionGrowth.PlaneConicFour

variable {K : Type} [Field K]

private def frequencyPolynomials (M : NormalForms K 4 4) (w : Vec K 4) (a : ℕ)
    (R T : Poly K (4+a)) : Fin (4+4) → Poly K (4+a) :=
  Fin.append (fun i ↦ X (i.castAdd a))
    (fun i ↦ T*C (w i)-R*rename (Fin.castAdd a) (M.outputs i))

private theorem frequencyPolynomials_degree (M : NormalForms K 4 4) (w : Vec K 4) (a : ℕ)
    (R T : Poly K (4+a)) (dr : R.totalDegree≤1) (dt : T.totalDegree≤1) :
    ∀ i,(frequencyPolynomials M w a R T i).totalDegree≤3 := by
  intro i
  cases i using Fin.addCases with
  | left i => simp [frequencyPolynomials]
  | right i =>
      rw [show frequencyPolynomials M w a R T (i.natAdd 4)=_ from Fin.append_right ..]
      apply (totalDegree_sub ..).trans (max_le _ _)
      · exact (totalDegree_mul ..).trans ((Nat.add_le_add dt (totalDegree_C ..).le).trans (by decide))
      · exact (totalDegree_mul ..).trans
          (Nat.add_le_add dr ((totalDegree_rename_le ..).trans (M.quadratic i).totalDegree_le))

private theorem frequencyPolynomials_point (M : NormalForms K 4 4) (w : Vec K 4) (a : ℕ)
    (R T : Poly K (4+a)) (S : Set (Vec K 4)) (p : Vec K 4) (hp : p∈S)
    (v : Vec K 4) (r t : K) (s : Vec K a) (hr : eval (Fin.append p s) R=r)
    (ht : eval (Fin.append p s) T=t) (rel : v+r • M.mapValue p=t • w) :
    Fin.append p v∈parametrizedImage S (frequencyPolynomials M w a R T) := by
  refine ⟨p,hp,s,funext fun i ↦ ?_⟩
  cases i using Fin.addCases with
  | left i => simp [frequencyPolynomials]
  | right i =>
      simp only [frequencyPolynomials,Fin.append_right,map_sub,map_mul,eval_C,eval_rename,Function.comp_def,
        Fin.append_left,hr,ht]
      have eq := congrFun rel i
      change v i+r*eval p (M.outputs i)=t*w i at eq
      linear_combination -eq

private theorem frequencySupports :
    ∃ b,∀ (K : Type) [Field K] [IsAlgClosed K] (M : NormalForms K 4 4)
      (w : Vec K 4) (V : Submodule K (Vec K 4)),finrank K V≤1 →
      ∃ S T U : Set (Vec K (4+4)),complexity S b ∧ complexity T b ∧ complexity U b ∧
        codimAtLeast S 2 ∧ codimAtLeast T 3 ∧ codimAtLeast U 6 ∧
        ∀ (p v : Vec K 4) (a d : K),v+a • M.mapValue p=d • w →
          Fin.append p v∈S ∧ (d=0 → Fin.append p v∈T) ∧
          (p∈V → v∈K ∙ w → Fin.append p v∈U) := by
  let d := 4+(4+1)+1
  obtain ⟨b₁,im₁⟩ := parametrizedImage_complexity 4 2 8 d 3
  obtain ⟨b₂,im₂⟩ := parametrizedImage_complexity 4 1 8 d 3
  refine ⟨max b₁ b₂,?_⟩
  intro K _ _ M w V line
  let whole : Chart K 4 := ⟨[],[]⟩
  have all : complexity (Set.univ : Set (Vec K 4)) d :=
    ⟨by decide,[whole],by simp [d],by simp [whole,Chart.bounded],by simp [whole,Chart.carrier]⟩
  let R : Poly K (4+2) := X ((0:Fin 2).natAdd 4)
  let T : Poly K (4+2) := X ((1:Fin 2).natAdd 4)
  let P : Poly K (4+1) := X ((0:Fin 1).natAdd 4)
  let F := frequencyPolynomials M w 2 R T
  let G := frequencyPolynomials M w 1 P 0
  let H := frequencyPolynomials M w 1 0 P
  let S := parametrizedImage (Set.univ : Set (Vec K 4)) F
  let W := parametrizedImage (Set.univ : Set (Vec K 4)) G
  let Z := parametrizedImage (V : Set (Vec K 4)) H
  have cx : complexity (V : Set (Vec K 4)) d := quadricZeroCentre_linearSpace_complexity V
  have dF := frequencyPolynomials_degree M w 2 R T (totalDegree_X ..).le (totalDegree_X ..).le
  have dG := frequencyPolynomials_degree M w 1 P 0 (totalDegree_X ..).le (by simp)
  have dH := frequencyPolynomials_degree M w 1 0 P (by simp) (totalDegree_X ..).le
  refine ⟨S,W,Z,(im₁ K _ _ all dF).enlarge (le_max_left ..),
    (im₂ K _ _ all dG).enlarge (le_max_right ..),(im₂ K _ _ cx dH).enlarge (le_max_right ..),
    Or.inr ⟨by decide,(parametrizedImage_dimension Set.univ F).trans_eq (by rw [affineDim_univ];decide)⟩,
    Or.inr ⟨by decide,(parametrizedImage_dimension Set.univ G).trans_eq (by rw [affineDim_univ];decide)⟩,
    Or.inr ⟨by decide,(parametrizedImage_dimension (V : Set (Vec K 4)) H).trans ?_⟩,?_⟩
  · rw [subspace_affineDim]
    calc
      _ ≤ (1 : WithBot ℕ∞)+1 := add_le_add (by exact_mod_cast line) le_rfl
      _ = ((4+4-6:ℕ):WithBot ℕ∞) := by decide
  intro p v u d rel
  refine ⟨frequencyPolynomials_point M w 2 R T _ p (Set.mem_univ _) v u d ![u,d]
    (by dsimp only [R];rw [eval_X,Fin.append_right];rfl)
    (by dsimp only [T];rw [eval_X,Fin.append_right];rfl) rel,?_,?_⟩
  · intro hd
    subst d
    exact frequencyPolynomials_point M w 1 P 0 _ p (Set.mem_univ _) v u 0 ![u]
      (by dsimp only [P];rw [eval_X,Fin.append_right];rfl) (map_zero _) rel
  · intro pp vw
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp vw
    apply frequencyPolynomials_point M w 1 0 P _ p pp v 0 c ![c] (map_zero _)
      (by dsimp only [P];rw [eval_X,Fin.append_right];rfl)
    rw [←hc,zero_smul,add_zero]

variable {k : Type} [Field k]
local notation "Ω" => Alg k

/-- Supports of joint codimensions two, three and six in the geometric
normal displacement and frequency. The marked endpoint conditions are
retained, and the support sets are defined for all geometric pairs. -/
theorem onPlaneCentre_supports (n : ℕ) :
    ∃ b,∀ (k : Type) [Field k] (E : Endpoint k n 4 4) (ind : LinearIndependent (Alg k) E.H)
      (e : Vec (Alg k) 4 ≃ₗ[Alg k] Vec (Alg k) 4) (A : Mat (Alg k) 3)
      (N : Matrix (Fin 4) (Fin 5) (Alg k)),Function.Injective Nᵀ.mulVecLin →
      (∀ x,endpointOutputValue E (e x)=N.mulVecLin (planeConicFiveValues A x)) →
      (∀ x∈E.normalOpen,(e.symm x) 0≠0) →
      ∃ S T U : Set (Vec (Alg k) (4+4)),complexity S b ∧ complexity T b ∧ complexity U b ∧
        codimAtLeast S 2 ∧ codimAtLeast T 3 ∧ codimAtLeast U 6 ∧
        (∀ (p v : Vec (Alg k) 4) (a : Alg k),v+a • endpointOutputValue E p=0 → Fin.append p v∈T) ∧
        ∀ (p v : Vec (Alg k) 4) (z : Vec (Alg k) (4+2)),z∈onPlaneCentre E ind e p v →
          Fin.append p v∈S ∧ (endpointOutputValue E p∈(Alg k) ∙ conicAxis N → Fin.append p v∈U) := by
  obtain ⟨b,bound⟩ := frequencySupports
  refine ⟨b,?_⟩
  intro k _ E ind e A N inj outputs off
  let W := conicAxis N
  let M := endpointNormalForms E ind
  obtain ⟨V,line,axis⟩ := displacementAxis e N A inj
  obtain ⟨S,T,U,cs,ct,cu,ds,dt,du,contains⟩ := bound (Alg k) M W V line
  refine ⟨S,T,U,cs,ct,cu,ds,dt,du,?_,?_⟩
  · intro p v a eq
    exact (contains p v a 0 (by rw [zero_smul];exact eq)).2.1 rfl
  intro p v z hz
  let s := back z 0+back z 1
  let a := back (m:=4) z 0*back z 1/s
  obtain ⟨px,_,_,_,_,Z,_,eq⟩ := onPlaneCentre_parameters E ind e A N outputs off p v z hz
  obtain ⟨hs,_,hu⟩ := contains p v a (-(s*quad A Z)) eq
  refine ⟨hs,?_⟩
  intro inAxis
  have hAxis : M.mapValue p∈(Alg k) ∙ W := inAxis
  apply hu (axis p px (by rw [←outputs,e.apply_symm_apply];exact inAxis))
  rw [show v=(-(s*quad A Z)) • W-a • M.mapValue p from eq_sub_of_add_eq eq]
  exact (Alg k ∙ W).sub_mem ((Alg k ∙ W).smul_mem _ (Submodule.mem_span_singleton_self _))
    ((Alg k ∙ W).smul_mem _ hAxis)

end DimensionGrowth.PlaneConicFour
