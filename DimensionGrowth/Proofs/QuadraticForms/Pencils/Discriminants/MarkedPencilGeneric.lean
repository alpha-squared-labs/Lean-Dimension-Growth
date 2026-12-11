/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.MarkedPencilIncidence
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.GenericHyperplaneMarkedPoint
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicParameters
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext

/-! Geometric irreducibility of the generic hyperplane through a chosen
smooth point. Its derivative at the marked point is a polynomial of
degree at most one in an independent slope, in every characteristic. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {r : ℕ}

def markedSlopeSlice (F : Poly k (r+1)) : Poly (FractionRing (Poly k r)) r :=
  map (algebraMap _ _) (markedHyperplanePolynomial F)

theorem markedSlopeSlice_eq (F : Poly k (r+1)) :
    let κ := algebraMap (Poly k r) (FractionRing (Poly k r))
    markedSlopeSlice F = parallelHyperplaneSlice (fun i ↦ κ (X i)) 0 (map (κ.comp C) F) := by
  unfold markedSlopeSlice markedHyperplanePolynomial
  rw [parallelHyperplaneSlice_map,map_zero,map_map]
  rfl

private theorem marked_origin (F : Poly k (r+1)) :
    eval 0 (markedHyperplanePolynomial F) = C (eval 0 F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [markedHyperplanePolynomial,parallelHyperplaneSlice]
  | add f g hf hg => simpa only [markedHyperplanePolynomial,parallelHyperplaneSlice,map_add] using congrArg₂ (·+·) hf hg
  | mul_X f i hf =>
    cases i using Fin.cases <;> simp [markedHyperplanePolynomial,parallelHyperplaneSlice,map_mul]

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- At a zero of the original equation the ideal of the incidence
polynomial meets no nonzero pure slope constant. -/
theorem markedSlopeSlice_irreducible [IsAlgClosed k] {n : ℕ} {F : Poly k (((n+1)+1)+1)}
    (irr : Irreducible F) (degree : 2≤F.totalDegree) (on : eval 0 F=0) : Irreducible (markedSlopeSlice F) := by
  let m := (n+1)+1
  let S := Poly k m
  let P := markedHyperplanePolynomial F
  let T := Poly (FractionRing S) m
  let M := (nonZeroDivisors S).map (C : S →+* Poly S m)
  let I := Ideal.span ({P} : Set (Poly S m))
  have pri : Prime P := (markedHyperplanePolynomial_irreducible irr degree).prime
  have base : eval 0 P=0 := (marked_origin F).trans (on ▸ C.map_zero)
  have disj : Disjoint (M : Set (Poly S m)) (I : Set (Poly S m)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨a,ha,rfl⟩ inI
    obtain ⟨U,eq⟩ := Ideal.mem_span_singleton.mp inI
    have v := congrArg (eval (0 : Vec S m)) eq
    rw [eval_C,map_mul,base,zero_mul] at v
    exact nonZeroDivisors.coe_ne_zero ⟨a,ha⟩ v
  have prI : I.IsPrime := (Ideal.span_singleton_prime pri.ne_zero).mpr pri
  have loc := IsLocalization.isPrime_of_isPrime_disjoint M T I prI disj
  rw [show I = Ideal.span {P} from rfl,Ideal.map_span,Set.image_singleton,MvPolynomial.algebraMap_def] at loc
  have nz : markedSlopeSlice F≠0 := (map_ne_zero_iff (map (algebraMap S (FractionRing S)))
    (map_injective _ (IsFractionRing.injective S (FractionRing S)))).mpr pri.ne_zero
  exact ((Ideal.span_singleton_prime nz).mp loc).irreducible

private theorem mappedZeroEval {A E : Type} [CommRing A] [CommRing E] (φ : A →+* E) (F : Poly A r) :
    eval 0 (map φ F)=φ (eval 0 F) := by
  have zero : φ ∘ (0 : Vec A r) = (0 : Vec E r) := funext fun _ ↦ φ.map_zero
  simpa only [zero] using (MvPolynomial.map_eval φ (0 : Vec A r) F).symm

theorem markedSlopeSlice_origin (F : Poly k (r+1)) :
    eval 0 (markedSlopeSlice F) = (algebraMap (Poly k r) (FractionRing (Poly k r))) (C (eval 0 F)) := by
  rw [markedSlopeSlice,mappedZeroEval,marked_origin]

/-- The generic slopes through the origin preserve smoothness of that
marked point whenever the original equation is smooth there. -/
theorem markedSlopeSlice_smooth {F : Poly k ((r+1)+1)} (smooth : ∃ i,eval 0 (pderiv i F)≠0) :
    ∃ i,eval 0 (pderiv i (markedSlopeSlice F))≠0 := by
  let S := Poly k (r+1)
  let κ := algebraMap S (FractionRing S)
  let φ := κ.comp (C : k →+* S)
  let w (i : Fin (r+1)) := κ (X i)
  have orig (f : Poly k ((r+1)+1)) : eval 0 (parallelHyperplaneSlice w 0 (map φ f))=φ (eval 0 f) := by
    change eval 0 (parallelHyperplaneSlice (fun i ↦ κ (X i)) 0 (map (κ.comp C) f)) = _
    rw [←markedSlopeSlice_eq,markedSlopeSlice_origin]
    rfl
  by_contra! bad
  have poly (i : Fin (r+1)) : X i*C (eval 0 (pderiv 0 F)) + C (eval 0 (pderiv i.succ F)) = (0:S) := by
    apply IsFractionRing.injective S (FractionRing S)
    have h := bad i
    rw [markedSlopeSlice_eq,parallelHyperplaneSlice_pderiv,pderiv_map,pderiv_map,map_add,map_mul,eval_C] at h
    change w i * eval 0 (parallelHyperplaneSlice w 0 (map φ (pderiv 0 F))) +
      eval 0 (parallelHyperplaneSlice w 0 (map φ (pderiv i.succ F))) = 0 at h
    rw [map_add,map_mul,map_zero]
    simp only [orig] at h
    exact h
  have tails (i : Fin (r+1)) : eval 0 (pderiv i.succ F)=0 := by
    simpa using congrArg (eval (0 : Vec k (r+1))) (poly i)
  have h := congrArg (eval (fun _ : Fin (r+1) ↦ (1:k))) (poly 0)
  rw [tails (0 : Fin (r+1)),map_zero,add_zero,map_mul,eval_X,eval_C,one_mul,map_zero] at h
  obtain ⟨i,ni⟩ := smooth
  exact ni (Fin.cases h tails i)

theorem markedSlopeSlice_geometric [IsAlgClosed k] {n : ℕ} {F : Poly k (((n+1)+1)+1)}
    (irr : Irreducible F) (degree : 2≤F.totalDegree) (on : eval 0 F=0) (smooth : ∃ i,eval 0 (pderiv i F)≠0) :
    Irreducible (geometric (markedSlopeSlice F)) := by
  obtain ⟨i,di⟩ := markedSlopeSlice_smooth smooth
  apply geometric_irreducible_of_smoothRationalPoint _ (markedSlopeSlice_irreducible irr degree on) 0 _ di
  rw [markedSlopeSlice_origin,on,map_zero,map_zero]

/-- Translating a hyperplane section commutes with translating its source.
The intercept is expressed in the original point coordinates. -/
theorem parallelHyperplaneSlice_markedTranslate (w : Vec k r) (p : Vec k (r+1)) (F : Poly k (r+1)) :
    parallelHyperplaneSlice w 0 (affineTranslate p F) =
      affineTranslate (Fin.tail p) (parallelHyperplaneSlice w (p 0 - ∑ i,w i*p i.succ) F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [parallelHyperplaneSlice,affineTranslate]
  | add f g hf hg => simpa only [parallelHyperplaneSlice,affineTranslate,map_add] using congrArg₂ (·+·) hf hg
  | mul_X f j hf =>
    simp only [parallelHyperplaneSlice,affineTranslate,map_mul] at hf ⊢
    rw [hf]
    congr 1
    cases j using Fin.cases with
    | zero =>
      simp [Fin.tail,map_sum,map_mul,mul_add,Finset.sum_add_distrib]
      ring
    | succ i => simp [Fin.tail]

private theorem translate_back (p : Vec k r) (F : Poly k r) :
    affineTranslate (-p) (affineTranslate p F)=F := by
  let u (a : Vec k r) := aeval (R:=k) (fun i ↦ X i + C (a i) : Fin r → Poly k r)
  have inv : (u (-p)).comp (u p) = AlgHom.id k _ := by ext i; simp [u]
  exact DFunLike.congr_fun inv F

theorem markedHyperplaneThrough_geometric [IsAlgClosed k] {n : ℕ} {F : Poly k (((n+1)+1)+1)}
    (irr : Irreducible F) (degree : 2≤F.totalDegree) (p : Vec k (((n+1)+1)+1)) (on : eval p F=0)
    (smooth : ∃ i,eval p (pderiv i F)≠0) :
    let S := Poly k ((n+1)+1)
    let κ := algebraMap S (FractionRing S)
    let φ := κ.comp (C : k →+* S)
    let w := fun i : Fin ((n+1)+1) ↦ κ (X i)
    let a := φ ∘ p
    Irreducible (geometric (parallelHyperplaneSlice w (a 0-∑ i,w i*a i.succ) (map φ F))) := by
  intro S κ φ w a
  have s : ∃ i,eval 0 (pderiv i (affineTranslate p F))≠0 := by
    obtain ⟨i,di⟩ := smooth
    exact ⟨i,by rwa [affineTranslate_pderiv,affineTranslate_eval,zero_add]⟩
  have good := markedSlopeSlice_geometric (affineTranslate_irreducible irr p) ((affineTranslate_degree p F).symm ▸ degree)
    (by rwa [affineTranslate_eval,zero_add]) s
  let B := parallelHyperplaneSlice w (a 0-∑ i,w i*a i.succ) (map φ F)
  have eq : markedSlopeSlice (affineTranslate p F) = affineTranslate (Fin.tail a) B := by
    rw [markedSlopeSlice_eq,affineTranslate_map]
    exact parallelHyperplaneSlice_markedTranslate w a (map φ F)
  rw [eq] at good
  change Irreducible (map _ (affineTranslate (Fin.tail a) B)) at good
  rw [affineTranslate_map] at good
  have back := affineTranslate_irreducible good (-(algebraMap _ _ ∘ Fin.tail a))
  rwa [translate_back] at back

end DimensionGrowth
