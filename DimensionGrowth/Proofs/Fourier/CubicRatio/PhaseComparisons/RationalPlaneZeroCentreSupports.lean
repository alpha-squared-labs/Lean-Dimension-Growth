/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RationalPlaneZeroCentrePair
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.QuadraticEndpointFreePhase
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Joint shift and frequency supports for an original-field zero centre.
The only free frequency coordinates are the two coordinates of the
annihilator of the plane and the scale. The flat ratio cuts their
parameter space by one genuine polynomial equation. -/
public noncomputable section
open Matrix MvPolynomial Module
open scoped Classical
namespace DimensionGrowth.RationalPlaneZeroCentre

set_option maxHeartbeats 600000 in
private theorem imagePair (d a : ℕ) (room : d+1≤a) :
    ∃ B : ℕ, ∀ (k : Type) [Field k] (cut : Poly k (d+1)) (out : Fin a → Poly k (d+1)),
      cut≠0 → cut.totalDegree≤4 → (∀ i,(out i).totalDegree≤4) →
      ∃ S T : Set (Vec (Alg k) a),complexity S B ∧ codimAtLeast S (a-(d+1)) ∧
        complexity T B ∧ codimAtLeast T (a-d) ∧ ∀ y : Vec k (d+1),
          geomGrid S (fun i ↦ eval y (out i)) ∧ (eval y cut=0 → geomGrid T (fun i ↦ eval y (out i))) := by
  obtain ⟨B,images⟩ := parametrizedImage_complexity (d+1) 0 a ((d+1)+4+1) 4
  refine ⟨B,?_⟩
  intro k _ cut out nz deg degrees
  let ι := algebraMap k (Alg k)
  let V : Chart (Alg k) (d+1) := ⟨[geometric cut],[]⟩
  let U := (Set.univ : Set (Vec (Alg k) (d+1)))
  let G i := geometric (out i)
  have degree (P : Poly k (d+1)) : (geometric P).totalDegree=P.totalDegree := by
    change (map ι P).totalDegree=P.totalDegree
    unfold totalDegree
    rw [MvPolynomial.support_map_of_injective P ι.injective]
  have dc := (degree cut).le.trans deg
  have bounded : V.bounded 4 := by simp [V,Chart.bounded,dc]
  let all : Chart (Alg k) (d+1) := ⟨[],[]⟩
  have whole : complexity U ((d+1)+4+1) :=
    ⟨by omega,[all],by simp,by simp [all,Chart.bounded],by simp [U,all,Chart.carrier]⟩
  have dim := hypersurface_dimAtMost (d:=d) ((map_ne_zero_iff _ (MvPolynomial.map_injective ι ι.injective)).mpr nz)
  have mem (y) : y∈V.carrier ↔ eval y (geometric cut)=0 := by simp [V,Chart.carrier]
  have small := (affineDim_mono (S:=V.carrier) (fun y hy ↦ (mem y).mp hy)).trans (affineDim_le_of_dimAtMost dim)
  let S := parametrizedImage (a:=0) U G
  let T := parametrizedImage (a:=0) V.carrier G
  have dg (i) : (G i).totalDegree≤4 := (degree (out i)).le.trans (degrees i)
  refine ⟨S,T,images (Alg k) _ G whole dg,Or.inr ⟨by omega,?_⟩,
    images (Alg k) _ G (Chart.complexity_carrier bounded) dg,Or.inr ⟨by omega,?_⟩,?_⟩
  · rw [Nat.sub_sub_self room]
    exact (parametrizedImage_dimension (a:=0) U G).trans_eq (by simp only [U,affineDim_univ,Nat.cast_zero,add_zero])
  · rw [Nat.sub_sub_self (by omega : d≤a)]
    exact (parametrizedImage_dimension (a:=0) V.carrier G).trans (by simpa only [Nat.cast_zero,add_zero] using small)
  intro y
  let w := extendVec ι y
  have lift (P : Poly k (d+1)) : eval w (geometric P)=ι (eval y P) := (MvPolynomial.map_eval ι y P).symm
  have tail : Fin.append w (0:Vec (Alg k) 0)=w := funext fun i ↦ Fin.append_left ..
  have value : (fun i ↦ eval (Fin.append w (0:Vec (Alg k) 0)) (G i))=extendVec ι (fun i ↦ eval y (out i)) := by
    rw [tail];exact funext fun i ↦ lift (out i)
  exact ⟨⟨w,Set.mem_univ _,0,value⟩,fun hy ↦ ⟨w,(mem _).mpr ((lift cut).trans (hy ▸ map_zero ι)),0,value⟩⟩

/-- Both supports are chosen before the residue-field character, and the
complexity bound is independent of the cubic and the plane frame. -/
theorem jointSupports (f : ℕ) :
    ∃ B, ∀ (k : Type) [Field k] (F : Poly k (f+4)) (_hom : F.IsHomogeneous 3)
      (e : Vec k (f+4) ≃ₗ[k] (Vec k (f+2) × Vec k 2)),
      ∃ S T : Set (Vec (Alg k) ((f+4)+(f+4))),complexity S B ∧ codimAtLeast S (f+1) ∧
        complexity T B ∧ codimAtLeast T (f+2) ∧ ∀ (h l : Vec k (f+4)) (u : k),
          normalCovector e (l+u • gradientAt F h)=0 →
            geomGrid S (Fin.append h l) ∧ (dot l h+2*u*eval h F=0 → geomGrid T (Fin.append h l)) := by
  let n := f+4
  obtain ⟨B,images⟩ := imagePair (n+2) (n+n) (by dsimp [n];omega)
  refine ⟨B,?_⟩
  intro k _ F hom e
  let P := endpointDualCoordinates e
  let A := P.symm.toLinearMap.comp (LinearMap.inr k (Vec k (f+2)) (Vec k 2))
  let inc := Fin.castAdd 3 (n:=n)
  let par (j : Fin 3) := j.natAdd n
  let lin (i : Fin n) : Poly k (n+3) := ∑ j : Fin 2, C (A.toMatrix' i j)*X (par j.succ)
  let W (i : Fin n) : Poly k (n+3) := lin i-X (par 0)*rename inc (pderiv i F)
  let out : Fin (n+n) → Poly k (n+3) := Fin.append (fun i ↦ X (inc i)) W
  let cut : Poly k (n+3) := (∑ i, W i*X (inc i))+2*X (par 0)*rename inc F
  have freq (h : Vec k n) (u : k) (b : Vec k 2) (i : Fin n) :
      eval (Fin.append h (Fin.cons u b)) (W i)=(A b-u • gradientAt F h) i := by
    have src : Fin.append h (Fin.cons u b) ∘ inc=h := funext (Fin.append_left h (Fin.cons u b))
    have tail (j : Fin 3) : Fin.append h (Fin.cons u b) (par j)=(Fin.cons u b : Vec k 3) j :=
      Fin.append_right h (Fin.cons u b) j
    have linval : eval (Fin.append h (Fin.cons u b)) (lin i)=A b i := by
      rw [←LinearMap.toMatrix'_mulVec A b]
      simp only [lin,map_sum,map_mul,eval_C,eval_X,tail,Fin.cons_succ,Matrix.mulVec,dotProduct]
    simp [W,linval,tail,eval_rename,src,gradientAt]
  have cutval (h : Vec k n) (u : k) (b : Vec k 2) :
      eval (Fin.append h (Fin.cons u b)) cut=dot (A b-u • gradientAt F h) h+2*u*eval h F := by
    have src : Fin.append h (Fin.cons u b) ∘ inc=h := funext (Fin.append_left h (Fin.cons u b))
    have first (i : Fin n) : Fin.append h (Fin.cons u b) (inc i)=h i := Fin.append_left ..
    have atU : Fin.append h (Fin.cons u b) (par 0)=u := Fin.append_right h (Fin.cons u b) 0
    simp [cut,eval_rename,src,freq,first,atU,dot];rfl
  have proper : cut≠0 := by
    let b : Vec k 2 := Pi.single 0 1
    have bn : b≠0 := fun hz ↦ (one_ne_zero : (1:k)≠0) (by simpa [b] using congrFun hz 0)
    have ab : A b≠0 := by
      intro az
      have back := congrArg P az
      have va : P (A b)=(0,b) := P.apply_symm_apply _
      rw [va,map_zero] at back
      exact bn (congrArg Prod.snd back)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ab
    intro z
    have v := cutval (Pi.single i 1) 0 b
    rw [z,map_zero] at v
    simp only [zero_smul,sub_zero,mul_zero,zero_mul,add_zero] at v
    exact hi ((dotProduct_single_one (A b) i).symm.trans v.symm)
  have dw (i : Fin n) : (W i).totalDegree≤3 := by
    apply (totalDegree_sub ..).trans (max_le ?_ ?_)
    · exact totalDegree_finsetSum_le fun j _ ↦ (isHomogeneous_C_mul_X _ _).totalDegree_le.trans (by decide)
    · exact (totalDegree_mul ..).trans (Nat.add_le_add (totalDegree_X _).le
        ((totalDegree_rename_le ..).trans (show (pderiv i F).IsHomogeneous 2 from hom.pderiv).totalDegree_le))
  have df : cut.totalDegree≤4 := by
    apply (totalDegree_add ..).trans (max_le ?_ ?_)
    · exact totalDegree_finsetSum_le fun i _ ↦ (totalDegree_mul ..).trans (Nat.add_le_add (dw i) (totalDegree_X _).le)
    · change (C (2:k)*X (par 0)*rename inc F).totalDegree≤4
      exact (totalDegree_mul ..).trans (Nat.add_le_add (isHomogeneous_C_mul_X _ _).totalDegree_le
        ((totalDegree_rename_le ..).trans hom.totalDegree_le))
  have dout (i) : (out i).totalDegree≤4 := by
    cases i using Fin.addCases (m:=n) (n:=n) with
    | left i => simp [out]
    | right i => exact (show out (i.natAdd n)=W i from Fin.append_right ..) ▸ (dw i).trans (by decide)
  obtain ⟨S,T,scomp,sd,tcomp,td,record⟩ := images k cut out proper df dout
  refine ⟨S,T,scomp,?_,tcomp,?_,?_⟩
  · simpa only [show n+n-(n+2+1)=f+1 by dsimp [n];omega] using sd
  · simpa only [show n+n-(n+2)=f+2 by dsimp [n];omega] using td
  intro h l u zero
  let v := l+u • gradientAt F h
  let b := (P v).2
  have first : (P v).1=0 := zero
  have av : A b=v := by
    apply P.injective
    change P (P.symm (0,b))=P v
    rw [P.apply_symm_apply]
    exact Prod.ext first.symm rfl
  have recov : A b-u • gradientAt F h=l := by rw [av];exact add_sub_cancel_right .. 
  have raw := record (Fin.append (m:=n) (n:=3) h (Fin.cons u b))
  have outval : (fun i ↦ eval (Fin.append h (Fin.cons u b)) (out i))=Fin.append (m:=n) (n:=n) h l := by
    funext i
    cases i using Fin.addCases (m:=n) (n:=n) with
    | left i => simp [out,inc]
    | right i => simpa only [out,Fin.append_right,freq] using congrFun recov i
  rw [outval,cutval,recov] at raw
  exact raw

end DimensionGrowth.RationalPlaneZeroCentre
