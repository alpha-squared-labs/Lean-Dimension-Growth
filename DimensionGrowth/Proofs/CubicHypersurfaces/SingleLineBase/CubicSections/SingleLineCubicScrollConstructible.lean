/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollNaturalRuling
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane

/-! Constructible ruling tests in the original displacement and output
parameters, using the actual quadratic map and the two binary coefficients. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SingleLineCubicScroll.Frame
variable {k : Type} [Field k] [IsAlgClosed k] {M : NormalForms k 4 4} (D : Frame M)

private abbrev PC {n m : ℕ} (F : Vec k n → Vec k m) :=
  ∀ i,∃ P : Poly k n,∀ x,eval x P=F x i

private abbrev CC {n : ℕ} (S : Set (Vec k n)) := ∃ b,complexity S b

omit [IsAlgClosed k] in
private theorem cf {n m : ℕ} (F : Fin m → Poly k n) : PC (fun x i ↦ eval x (F i)) := fun i ↦ ⟨F i,fun _ ↦ rfl⟩

omit [IsAlgClosed k] in
private theorem axis {n m : ℕ} (ι : Fin m → Fin n) : PC (fun x : Vec k n ↦ x ∘ ι) := fun i ↦ ⟨X (ι i),fun _ ↦ eval_X _⟩

omit [IsAlgClosed k] in
private theorem chain {n m d : ℕ} {F : Vec k n → Vec k m} {G : Vec k m → Vec k d}
    (hf : PC F) (hg : PC G) : PC (fun x ↦ G (F x)) := by
  choose A ha using hf
  intro i
  obtain ⟨P,hP⟩ := hg i
  refine ⟨aeval A P,fun x ↦ ?_⟩
  change aeval (R:=k) x (aeval A P)=_
  rw [comp_aeval_apply,aeval_eq_eval,show (fun i ↦ aeval (R:=k) x (A i))=F x from funext fun j ↦ ha j x,hP]

omit [IsAlgClosed k] in
private theorem linear {n m : ℕ} (L : Vec k n →ₗ[k] Vec k m) : PC L := fun i ↦
  ⟨functionalPolynomial ((LinearMap.proj i).comp L),fun x ↦ eval_functionalPolynomial _ x⟩

omit [IsAlgClosed k] in
private theorem multiplied {n m : ℕ} {F : Vec k n → Vec k m} (hf : PC F) (i : Fin n) :
    PC (fun x ↦ x i • F x) := by
  intro j;obtain ⟨P,h⟩ := hf j;exact ⟨X i*P,fun x ↦ by simp [h]⟩

omit [IsAlgClosed k] in
private theorem plus {n m : ℕ} {F G : Vec k n → Vec k m} (hf : PC F) (hg : PC G) :
    PC (fun x ↦ F x+G x) := by
  intro j;obtain ⟨P,h⟩ := hf j;obtain ⟨Q,e⟩ := hg j;exact ⟨P+Q,fun x ↦ by simp [h,e]⟩

omit [IsAlgClosed k] in
private theorem equals {n m : ℕ} {F G : Vec k n → Vec k m} (hf : PC F) (hg : PC G) :
    CC {x | F x=G x} := by
  choose P h using hf;choose Q e using hg
  let A : Chart k n := ⟨List.ofFn (fun i ↦ P i-Q i),[]⟩
  obtain ⟨d,hd⟩ := A.exists_bound
  refine ⟨n+d+1,?_⟩
  have read : A.carrier={x | F x=G x} := by ext x;simp [A,Chart.carrier,h,e,funext_iff,sub_eq_zero]
  rw [←read];exact Chart.complexity_carrier hd

omit [IsAlgClosed k] in
private theorem compl {n : ℕ} {S : Set (Vec k n)} (cs : CC S) : CC Sᶜ := by
  obtain ⟨b,h⟩ := cs;obtain ⟨c,comp⟩ := constructibleComplement_bound n b;exact ⟨c,comp k S h⟩

omit [IsAlgClosed k] in
private theorem meet {n : ℕ} {S T : Set (Vec k n)} (hs : CC S) (ht : CC T) : CC (S∩T) := by
  obtain ⟨_,h⟩ := hs;obtain ⟨_,t⟩ := ht;exact ⟨_,h.inter t⟩

private theorem existsTail {n m : ℕ} (P : Vec k n → Vec k m → Prop)
    (cs : CC {z : Vec k (n+m) | P (front z) (back z)}) : CC {x | ∃ y,P x y} := by
  let S := {z : Vec k (n+m) | P (front z) (back z)}
  obtain ⟨b,h⟩ := cs
  obtain ⟨c,im⟩ := constructibleCoordinateImage_bound (n+m) n b (Fin.castAdd m)
  have eq : (fun x : Vec k (n+m) ↦ x ∘ Fin.castAdd m) '' S={x | ∃ y,P x y} := by
    ext x;constructor
    · rintro ⟨z,hz,rfl⟩;exact ⟨back z,hz⟩
    rintro ⟨y,hy⟩
    have a : front (n:=m) (Fin.append x y)=x := funext (Fin.append_left x y)
    have d : back (m:=n) (Fin.append x y)=y := funext (Fin.append_right x y)
    exact ⟨Fin.append x y,by change P _ _;rwa [a,d],a⟩
  exact ⟨c,eq ▸ im k S h⟩

omit [IsAlgClosed k] in
private theorem moment : PC (binaryMomentValue (k:=k)) := by
  intro i;fin_cases i
  · exact ⟨X 0^2,fun x ↦ by simp [binaryMomentValue]⟩
  · exact ⟨X 0*X 1,fun x ↦ by simp [binaryMomentValue]⟩
  · exact ⟨X 1^2,fun x ↦ by simp [binaryMomentValue]⟩

private theorem rulingTest {n : ℕ} {F : Vec k n → Vec k 4} {P : Vec k n → Vec k 2} (hf : PC F) (hp : PC P) :
    CC {x | F x∈(D.rulingMap (P x)).range} := by
  let A := (D.output.symm.toLinearMap.comp (D.q.prod D.h))
  let B := D.output.symm.toLinearMap.comp (LinearMap.inr k (Vec k 2) (Vec k 2))
  have read (x y : Vec k 2) : D.rulingMap x y=y 0 • A (binaryMomentValue x)+y 1 • B x := by
    change D.output.symm (y 0 • (D.q (binaryMomentValue x),D.h (binaryMomentValue x))+y 1 • (0,x))=_
    rw [map_add,map_smul,map_smul];rfl
  apply existsTail (fun x u ↦ D.rulingMap (P x) u=F x)
  have head := axis (k:=k) (Fin.castAdd 2 : Fin n → Fin (n+2))
  simp only [read]
  exact equals (plus (multiplied (chain (chain (chain head hp) moment) (linear A)) ((0:Fin 2).natAdd n))
    (multiplied (chain (chain head hp) (linear B)) ((1:Fin 2).natAdd n))) (chain head hf)

private theorem spanTest {n : ℕ} {F P : Vec k n → Vec k 2} (hf : PC F) (hp : PC P) :
    CC {x | F x∈k ∙ P x} := by
  have eq : {x | F x∈k ∙ P x}={x | ∃ a : Vec k 1,a 0 • P x=F x} := by
    ext x;constructor
    · rintro h;obtain ⟨c,h⟩ := Submodule.mem_span_singleton.mp h;exact ⟨![c],h⟩
    rintro ⟨a,ha⟩;exact Submodule.mem_span_singleton.mpr ⟨_,ha⟩
  rw [eq]
  apply existsTail (fun x a ↦ a 0 • P x=F x)
  have h := axis (k:=k) (Fin.castAdd 1 : Fin n → Fin (n+1))
  exact equals (multiplied (chain h hp) ((0:Fin 1).natAdd n)) (chain h hf)

def foreignDisplacements : Set (Vec k 4) := {p | D.horizontal (M.mapValue p)≠0 ∧
  ∃ y : Vec k 2,y∉k ∙ D.baseCoordinate p ∧ M.mapValue p∈(D.rulingMap y).range}

def rulingPair : Set (Vec k 8) := {z | M.mapValue (front (n:=4) z)≠0 ∧ ∃ y : Vec k 2,
    M.mapValue (front (n:=4) z)∈(D.rulingMap y).range ∧ back (m:=4) z∈(D.rulingMap y).range}

omit [IsAlgClosed k] in
private theorem normalPC (M : NormalForms k 4 4) : PC M.mapValue := cf M.outputs

omit [IsAlgClosed k] in
private theorem nullPC {n m : ℕ} : PC (fun _ : Vec k n ↦ (0 : Vec k m)) := fun _ ↦ ⟨0,fun _ ↦ map_zero _⟩

theorem foreignDisplacements_constructible : ∃ b,complexity D.foreignDisplacements b := by
  have h := axis (k:=k) (Fin.castAdd 2 : Fin 4 → Fin 6)
  have t := axis (k:=k) (Fin.natAdd 4 : Fin 2 → Fin 6)
  exact meet (compl (equals (chain (normalPC M) (linear D.horizontal)) nullPC))
    (existsTail (fun p y ↦ y∉k ∙ D.baseCoordinate p ∧ M.mapValue p∈(D.rulingMap y).range)
      (meet (compl (spanTest t (chain h (linear D.baseCoordinate))))
        (D.rulingTest (chain h (normalPC M)) t)))

theorem rulingPair_constructible : ∃ b,complexity D.rulingPair b := by
  have h := axis (k:=k) (Fin.castAdd 4 : Fin 4 → Fin 8)
  have t := axis (k:=k) (Fin.natAdd 4 : Fin 4 → Fin 8)
  have u := axis (k:=k) (Fin.castAdd 2 : Fin 8 → Fin 10)
  have y := axis (k:=k) (Fin.natAdd 8 : Fin 2 → Fin 10)
  exact meet (compl (equals (chain h (normalPC M)) nullPC))
    (existsTail (fun z y ↦ M.mapValue (front (n:=4) z)∈(D.rulingMap y).range ∧ back (m:=4) z∈(D.rulingMap y).range)
      (meet (D.rulingTest (chain u (chain h (normalPC M))) y) (D.rulingTest (chain u t) y)))

end DimensionGrowth.SingleLineCubicScroll.Frame
