/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.TangentCurveSections
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularPencilCentre
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianWitness

/-! Uniform images of hypersurfaces in the original shift and
frequency coordinates. The middle zero-centre row uses the flat ratio
equation on the coordinates (h,U,l). -/
public noncomputable section
open Matrix MvPolynomial Module
open scoped Classical
namespace DimensionGrowth.Pencil.ZeroCentre
variable {k : Type} [Field k]

theorem polynomialImages (d N e : ℕ) (size : d+1≤N) (one : 1≤e) :
    ∃ B : ℕ, ∀ (k : Type) [Field k] (f : Poly k (d+1)) (out : Fin N → Poly k (d+1)),
      f≠0 → f.totalDegree≤e → (∀ i,(out i).totalDegree≤e) →
      ∃ S T : Set (Vec (Alg k) N),
        complexity S B ∧ codimAtLeast S (N-(d+1)) ∧ complexity T B ∧ codimAtLeast T (N-d) ∧
        ∀ y : Vec k (d+1), geomGrid S (fun i ↦ eval y (out i)) ∧
          (eval y f=0 → geomGrid T (fun i ↦ eval y (out i))) := by
  obtain ⟨B,images⟩ := parametrizedImage_complexity (d+1) 0 N ((d+1)+e+1) e
  refine ⟨B,?_⟩
  intro k _ f out nz deg degrees
  let ι := algebraMap k (Alg k)
  let cut : Chart (Alg k) (d+1) := ⟨[geometric f],[]⟩
  let whole : Chart (Alg k) (d+1) := ⟨[],[]⟩
  let G i := geometric (out i)
  have degree (P : Poly k (d+1)) : (geometric P).totalDegree=P.totalDegree := by
    change (map ι P).totalDegree=P.totalDegree
    unfold totalDegree
    rw [MvPolynomial.support_map_of_injective P ι.injective]
  have dc := (degree f).le.trans deg
  have bounded : cut.bounded e := by simpa [cut,Chart.bounded] using And.intro one dc
  have allBounded : whole.bounded e := by simp [whole,Chart.bounded]
  have dim := hypersurface_dimAtMost (d:=d) ((map_ne_zero_iff _ (MvPolynomial.map_injective ι ι.injective)).mpr nz)
  have mem (y : Vec (Alg k) (d+1)) : y∈cut.carrier ↔ eval y (geometric f)=0 := by simp [cut,Chart.carrier]
  have bound : affineDim cut.carrier≤(d : WithBot ℕ∞) :=
    (affineDim_mono (fun y h ↦ (mem y).mp h)).trans (affineDim_le_of_dimAtMost dim)
  let S := parametrizedImage (a:=0) whole.carrier G
  let T := parametrizedImage (a:=0) cut.carrier G
  have dg (i) := (degree (out i)).le.trans (degrees i)
  refine ⟨S,T,images (Alg k) _ G (Chart.complexity_carrier allBounded) dg,Or.inr ⟨by omega,?_⟩,
    images (Alg k) _ G (Chart.complexity_carrier bounded) dg,Or.inr ⟨by omega,?_⟩,?_⟩
  · have h := parametrizedImage_dimension (a:=0) whole.carrier G
    simpa [S,Nat.sub_sub_self size,whole,Chart.carrier,affineDim_univ] using h
  · have h := parametrizedImage_dimension (a:=0) cut.carrier G
    simpa [Nat.sub_sub_self (show d≤N by omega)] using h.trans (by simpa using bound : affineDim cut.carrier+(0:ℕ)≤d)
  intro y
  let w := extendVec ι y
  have lift (P : Poly k (d+1)) : eval w (geometric P)=ι (eval y P) := (MvPolynomial.map_eval ι y P).symm
  have tail : Fin.append w (0:Vec (Alg k) 0)=w := funext fun i ↦ Fin.append_left ..
  have hit : (fun i ↦ eval (Fin.append w (0 : Vec (Alg k) 0)) (G i))=extendVec ι (fun i ↦ eval y (out i)) := by
    rw [tail]; exact funext fun i ↦ lift (out i)
  exact ⟨⟨w,by simp [whole,Chart.carrier],0,hit⟩,fun hy ↦ ⟨w,(mem _).mpr ((lift f).trans (hy ▸ map_zero ι)),0,hit⟩⟩

/-- Nonzero compatible scales lie in codimension m-1. Imposing the
flat ratio cuts the image by one further independent frequency equation. -/
theorem compatibleScaleSupports (m : ℕ) (size : 1≤m) :
    ∃ B : ℕ, ∀ (k : Type) [Field k] (F : Poly k (m+2)) (_hom : F.IsHomogeneous 3),
    ∃ S T : Set (Vec (Alg k) ((m+2)+(m+2))),
      complexity S B ∧ codimAtLeast S (m-1) ∧ complexity T B ∧ codimAtLeast T m ∧
      ∀ (h w : Vec k (m+2)) (u : k),front (m:=m) (n:=2) w+u • front (m:=m) (n:=2) (gradientAt F h)=0 →
        geomGrid S (Fin.append h w) ∧ (2*u*eval h F+dot w h=0 → geomGrid T (Fin.append h w)) := by
  obtain ⟨B,images⟩ := polynomialImages (m+4) ((m+2)+(m+2)) 10 (by omega) (by decide)
  refine ⟨B,?_⟩
  intro k _ F hom
  let inc := Fin.castAdd 3 (n:=m+2)
  let par (j : Fin 3) := j.natAdd (m+2)
  let w (i : Fin m) : Poly k ((m+2)+3) := -X (par 0)*rename inc (pderiv (i.castAdd 2) F)
  let l (i : Fin 2) : Poly k ((m+2)+3) := X (par i.succ)
  let W := Fin.append w l
  let out : Fin ((m+2)+(m+2)) → Poly k ((m+2)+3) := Fin.append (fun i ↦ X (inc i)) W
  let f : Poly k ((m+2)+3) := 2*X (par 0)*rename inc F + ∑ i,W i*X (inc i)
  have atU (h : Vec k (m+2)) (a : Vec k 3) : Fin.append h a ((0:Fin 3).natAdd (m+2))=a 0 := Fin.append_right h a 0
  have values (h : Vec k (m+2)) (a : Vec k 3) (i : Fin (m+2)) :
      eval (Fin.append h a) (W i)=Fin.append (-a 0 • front (m:=m) (n:=2) (gradientAt F h)) (fun j : Fin 2 ↦ a j.succ) i := by
    have src : Fin.append h a ∘ inc=h := funext (Fin.append_left h a)
    cases i using Fin.addCases (m:=m) (n:=2) with
    | left i => simp [W,w,par,Fin.append_left,eval_rename,src,front,gradientAt,atU]
    | right j => simp [W,l,par,Fin.append_right]
  have value (h : Vec k (m+2)) (a : Vec k 3) : eval (Fin.append h a) f=2*a 0*eval h F+
      dot (Fin.append (-a 0 • front (m:=m) (n:=2) (gradientAt F h)) (fun j : Fin 2 ↦ a j.succ)) h := by
    have src : Fin.append h a ∘ inc=h := funext (Fin.append_left h a)
    simp [f,eval_rename,src,values,inc,par,dot,-Fin.natAdd_eq_addNat,atU]
  have proper : f≠0 := by
    intro z
    let h : Vec k (m+2) := Pi.single ((0:Fin 2).natAdd m) 1
    have e := value h (![0,1,0] : Vec k 3)
    rw [z,map_zero] at e
    have last (l : Vec k 2) : Fin.append (0:Vec k m) l ((0:Fin 2).natAdd m)=l 0 := Fin.append_right _ _ 0
    simp [h,dot,Pi.single_apply,last] at e
  have dw (i : Fin (m+2)) : (W i).totalDegree≤3 := by
    cases i using Fin.addCases (m:=m) (n:=2) with
    | left i =>
      rw [show W (i.castAdd 2)=w i from Fin.append_left ..]
      exact (totalDegree_mul ..).trans (Nat.add_le_add (by simp : (-X (par 0):Poly k ((m+2)+3)).totalDegree≤1)
        ((totalDegree_rename_le ..).trans (show (pderiv (i.castAdd 2) F).IsHomogeneous 2 from hom.pderiv).totalDegree_le))
    | right j => rw [show W (j.natAdd m)=l j from Fin.append_right ..]; simp [l]
  have df : f.totalDegree≤10 := by
    apply (totalDegree_add ..).trans (max_le ?_ ?_)
    · change (MvPolynomial.C (2:k)*X (par 0)*rename inc F).totalDegree≤10
      exact (totalDegree_mul ..).trans ((Nat.add_le_add (isHomogeneous_C_mul_X _ _).totalDegree_le
        ((totalDegree_rename_le ..).trans hom.totalDegree_le)).trans (by decide))
    · exact (totalDegree_finsetSum ..).trans (Finset.sup_le fun i _ ↦ (totalDegree_mul ..).trans
        ((Nat.add_le_add (dw i) (totalDegree_X _).le).trans (by decide)))
  have dout (i) : (out i).totalDegree≤10 := by
    cases i using Fin.addCases (m:=m+2) (n:=m+2) with
    | left i => simp [out]
    | right i => exact (show out (i.natAdd (m+2))=W i from Fin.append_right ..) ▸ (dw i).trans (by decide)
  obtain ⟨S,T,cs,ds,ct,dt,record⟩ := images k f out proper df dout
  refine ⟨S,T,cs,by simpa only [show (m+2)+(m+2)-(m+4+1)=m-1 by omega] using ds,ct,
    by simpa only [show (m+2)+(m+2)-(m+4)=m by omega] using dt,?_⟩
  intro h v u compatible
  let a : Vec k 3 := Fin.cons u (back (m:=m) (n:=2) v)
  have freq : Fin.append (-a 0 • front (m:=m) (n:=2) (gradientAt F h)) (fun j : Fin 2 ↦ a j.succ)=v := by
    have first := add_eq_zero_iff_eq_neg.mp compatible
    rw [show a 0=u from rfl,neg_smul,←first]
    exact Fin.append_castAdd_natAdd
  have eq (i) := (values h a i).trans (congrFun freq i)
  let y := Fin.append (m:=m+2) (n:=3) h a
  have read : Fin.append h v=fun i ↦ eval y (out i) := by
    funext i
    cases i using Fin.addCases (m:=m+2) (n:=m+2) with
    | left i => simp [out,inc,y]
    | right i => simpa [out,y,-Fin.natAdd_eq_addNat] using (eq i).symm
  rw [read]
  exact ⟨(record y).1,fun flat ↦ (record y).2 (by dsimp [y]; rw [value,freq]; exact flat)⟩

end DimensionGrowth.Pencil.ZeroCentre
