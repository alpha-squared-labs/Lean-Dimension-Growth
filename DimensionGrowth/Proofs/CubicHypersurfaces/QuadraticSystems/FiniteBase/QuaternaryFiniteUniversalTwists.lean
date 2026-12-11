/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.PolynomialFamilyTwists
public import DimensionGrowth.Statements.FiniteModels
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollUniversalDomain

/-! A residue-field Fourier family for the `Claim.finiteFourNormalBase` incidence with nonzero
outputs at both endpoints. The ordered geometric quadratic coefficients
are base parameters of this family. -/
@[expose] public noncomputable section
open Matrix MvPolynomial Module
open scoped Classical
namespace DimensionGrowth.QuaternaryFiniteTwists

abbrev Parameters (f : ℕ) := f*16+(4+f)

def entry {f : ℕ} (i : Fin f) (j l : Fin 4) : Fin (f*16) := finProdFinEquiv (i,finProdFinEquiv (j,l))

def quadraticRead {R : Type*} [CommRing R] {f : ℕ} (c : Vec R (f*16)) (x : Vec R 4) : Vec R f :=
  fun i ↦ ∑ j,x j * ∑ l,c (entry i j l)*x l

theorem quadraticParameters {K : Type} [Field K] [NeZero (2:K)] {f : ℕ} (M : NormalForms K 4 f) :
    ∃ c : Vec K (f*16),∀ x,quadraticRead c x=M.mapValue x := by
  choose A _ _ diag using fun i ↦ quadric_gradient (M.quadratic i)
  let e : Fin f × Fin 16 ≃ Fin (f*16) := finProdFinEquiv
  let u : Fin 4 × Fin 4 ≃ Fin 16 := finProdFinEquiv
  let c : Vec K (f*16) := fun d ↦ (2:K)⁻¹*A (e.symm d).1 (u.symm (e.symm d).2).1 (u.symm (e.symm d).2).2
  refine ⟨c,fun x ↦ funext fun i ↦ ?_⟩
  have read (j l : Fin 4) : c (entry i j l)=(2:K)⁻¹*A i j l := by
    change (2:K)⁻¹*A (e.symm (e (i,u (j,l)))).1 (u.symm (e.symm (e (i,u (j,l)))).2).1 (u.symm (e.symm (e (i,u (j,l)))).2).2=_
    simp only [Equiv.symm_apply_apply]
  have eq : quadraticRead c x i=(2:K)⁻¹*quad (A i) x := by
    simp only [quadraticRead,read,quad,dot,mulVec,dotProduct]
    simp_rw [mul_assoc,←Finset.mul_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [eq,diag,←mul_assoc,inv_mul_cancel₀ (NeZero.ne _),one_mul]
  rfl

def value {R : Type*} [CommRing R] {f : ℕ} (s : Bool) (y : Vec R (Parameters f)) (x : Vec R 6) : Vec R f :=
  quadraticRead (front (n:=4+f) y) (front (m:=4) (n:=2) x + if s then front (n:=f) (back (m:=f*16) y) else 0)

def scalar {R : Type*} [CommRing R] (x : Vec R 6) : R :=
  let b := back (m:=4) (n:=2) x 0
  let r := back (m:=4) (n:=2) x 1
  b*r*(b+r)

def rel {R : Type*} [CommRing R] {f : ℕ} (y : Vec R (Parameters f)) (x : Vec R 6) : Vec R f :=
  back (m:=4) (n:=2) x 0 • value false y x + back (m:=4) (n:=2) x 1 • value true y x + back (m:=4) (back (m:=f*16) y)

def twist {R : Type*} [CommRing R] {f : ℕ} (y : Vec R (Parameters f)) (x : Vec R 6) : Vec R (f+4) :=
  Fin.append (back (m:=4) (n:=2) x 1 • value true y x) (front (m:=4) (n:=2) x)

def Y (f : ℕ) : Vec (Poly ℤ (Parameters f+6)) (Parameters f) := fun i ↦ X (i.castAdd 6)
def Xs (f : ℕ) : Vec (Poly ℤ (Parameters f+6)) 6 := fun i ↦ X (i.natAdd (Parameters f))

private theorem natural {R S : Type*} [CommRing R] [CommRing S] {f : ℕ} (g : R →+* S)
    (y : Vec R (Parameters f)) (x : Vec R 6) :
    g (scalar x)=scalar (g ∘ x) ∧ (∀ s i,g (value s y x i)=value s (g ∘ y) (g ∘ x) i) ∧
    (∀ i,g (rel y x i)=rel (g ∘ y) (g ∘ x) i) ∧ ∀ i,g (twist y x i)=twist (g ∘ y) (g ∘ x) i := by
  have val (s : Bool) (i : Fin f) : g (value s y x i)=value s (g ∘ y) (g ∘ x) i := by
    cases s <;> simp [value,quadraticRead,map_sum,front,back]
  refine ⟨by simp [scalar,back],val,fun i ↦ by simp [rel,val,back],fun i ↦ ?_⟩
  cases i using Fin.addCases with
  | left i => simp [twist,val,back]
  | right i => simp [twist,front]

open SingleLineCubicScroll.Universal in
private theorem evaluate {K : Type} [Field K] {f : ℕ} (y : Vec K (Parameters f)) (x : Vec K 6) :
    let g := (eval (Fin.append y x)).comp (map (Int.castRingHom K))
    g (scalar (Xs f))=scalar x ∧ (∀ s i,g (value s (Y f) (Xs f) i)=value s y x i) ∧
    (∀ i,g (rel (Y f) (Xs f) i)=rel y x i) ∧ ∀ i,g (twist (Y f) (Xs f) i)=twist y x i := by
  intro g
  have yy : g ∘ Y f=y := funext fun i ↦ by simp [g,Y]
  have xx : g ∘ Xs f=x := funext fun i ↦ by simp [g,Xs]
  simpa only [yy,xx] using natural g (Y f) (Xs f)

def raw {K : Type} [Field K] {f : ℕ} (y : Vec K (Parameters f)) : Set (Vec K 6) :=
  {x | scalar x≠0 ∧ value false y x≠0 ∧ value true y x≠0 ∧ rel y x=0}

def family (k : Type) [Field k] (f : ℕ) : Twists k (Parameters f) 6 (f+4) where
  domain := raw
  phase := 0
  outputs i := map (Int.castRingHom k) (twist (Y f) (Xs f) i)

variable {k : Type} [Field k] {f : ℕ}

private theorem family_D (y : Vec (Alg k) (Parameters f)) (x : Vec (Alg k) 6) :
    (family k f).D y x=twist y x := by
  funext i
  change eval (Fin.append y x) (map (algebraMap k (Alg k)) (map _ _))=_
  rw [MvPolynomial.map_map,show (algebraMap k (Alg k)).comp (Int.castRingHom k)=Int.castRingHom (Alg k) from Subsingleton.elim _ _]
  exact (evaluate y x).2.2.2 i

/-- Injectivity of the endpoint map also holds at the parameter values
with dependent coefficient rows. -/
theorem finiteFibres (k : Type) [Field k] (f : ℕ) : (family k f).finiteFibres := by
  intro y w
  apply Set.Subsingleton.finite
  rintro x ⟨hx,ex⟩ t ⟨ht,et⟩
  have equal : twist y x=twist y t := (family_D y x).symm.trans (ex.trans (et.symm.trans (family_D y t)))
  have head : front (m:=4) (n:=2) x=front (m:=4) (n:=2) t :=
    funext fun i ↦ by simpa only [twist,Fin.append_right] using congrFun equal (i.natAdd f)
  have read (s) : value s y x=value s y t := by simp only [value,head]
  have second : back (m:=4) (n:=2) x 1=back (m:=4) (n:=2) t 1 := by
    apply smul_left_injective (Alg k) ht.2.2.1
    rw [←read true]
    funext i
    simpa only [twist,Fin.append_left,read] using congrFun equal (i.castAdd 4)
  have sum := hx.2.2.2.trans ht.2.2.2.symm
  change _+_+_= _+_+_ at sum
  rw [read false,read true,second] at sum
  have first := smul_left_injective (Alg k) ht.2.1 (add_right_cancel (add_right_cancel sum))
  have tail : back (m:=4) (n:=2) x=back (m:=4) (n:=2) t := funext fun i ↦ by fin_cases i <;> assumption
  exact Fin.append_castAdd_natAdd.symm.trans ((congrArg₂ Fin.append head tail).trans Fin.append_castAdd_natAdd)

open SingleLineCubicScroll.Universal in
theorem family_size (f : ℕ) : ∃ b,∀ (k : Type) [Field k],(family k f).size b := by
  let A : Fin 1 → Poly ℤ (Parameters f+6) := fun _ ↦ scalar (Xs f)
  let L (s) := value s (Y f) (Xs f)
  let R := rel (Y f) (Xs f)
  let D := twist (Y f) (Xs f)
  obtain ⟨da,ca⟩ := nonzeros_size A
  obtain ⟨dl,cl⟩ := nonzeros_size (L false)
  obtain ⟨dr,cr⟩ := nonzeros_size (L true)
  obtain ⟨de,ce⟩ := zeros_size R
  let meet (a b : ℕ) := a+b+a*b
  let d := meet da (meet dl (meet dr de))
  have size (K : Type) [Field K] : complexity (joint (raw (K:=K) (f:=f))) d := by
    have eq : joint (raw (K:=K) (f:=f))={u : Vec K (Parameters f+6) | integerRead A u≠0} ∩
        ({u | integerRead (L false) u≠0} ∩ ({u | integerRead (L true) u≠0} ∩ {u | integerRead R u=0})) := by
      ext u
      let y := front (m:=Parameters f) (n:=6) u
      let x := back (m:=Parameters f) (n:=6) u
      have read := evaluate y x
      simp only [RingHom.comp_apply,show Fin.append y x=u from Fin.append_castAdd_natAdd] at read
      have sc : integerRead A u=0 ↔ scalar x=0 := ⟨fun h ↦ read.1.symm.trans (congrFun h 0),
        fun h ↦ funext fun _ ↦ read.1.trans h⟩
      have val (s) : integerRead (L s) u=value s y x := funext (read.2.1 s)
      have r : integerRead R u=rel y x := funext read.2.2.1
      change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _)
      simp only [Set.mem_ofPred_eq,val,r]
      exact and_congr (not_congr sc.symm) Iff.rfl
    rw [eq]
    exact (ca K).inter ((cl K).inter ((cr K).inter (ce K)))
  obtain ⟨b,test⟩ := polynomialTwists_size (Parameters f) 6 (f+4) d (bound D)
  refine ⟨b,fun k _ ↦ test k _ rfl (size (Alg k)) (by simp [family]) (integers_degree D) ?_⟩
  intro σ y x
  let g := σ.toRingHom
  have eq := natural g y x
  have ne {m : ℕ} (a : Vec (Alg k) m) : extendVec g a=0 ↔ a=0 := by simp [funext_iff,extendVec,g]
  have val (s) : value s (extendVec g y) (extendVec g x)=extendVec g (value s y x) := funext fun i ↦ (eq.2.1 s i).symm
  have r : rel (extendVec g y) (extendVec g x)=extendVec g (rel y x) := funext fun i ↦ (eq.2.2.1 i).symm
  change (scalar (extendVec g x)≠0 ∧ _≠0 ∧ _≠0 ∧ _=0) ↔ _
  rw [←show g (scalar x)=scalar (extendVec g x) from eq.1,val,val,r]
  change (g (scalar x)≠0 ∧ _ ∧ _ ∧ _ ) ↔ scalar x≠0 ∧ value false y x≠0 ∧ value true y x≠0 ∧ rel y x=0
  exact and_congr (map_ne_zero g) (and_congr (not_congr (ne _)) (and_congr (not_congr (ne _)) (ne _)))

/-- Freezing the coefficient parameters recovers the domain and the
ordered Fourier outputs of the originally given geometric quadrics. -/
theorem frozen (M : NormalForms (Alg k) 4 f) (c : Vec (Alg k) (f*16))
    (read : ∀ x,quadraticRead c x=M.mapValue x) (z : Vec (Alg k) (4+f)) :
    (family k f).domain (Fin.append c z)=twoEndpointFiber M (front z) (back z) ∧
    ∀ x,(family k f).D (Fin.append c z) x=Fin.append
      (back (m:=4) (n:=2) x 1 • M.mapValue (front (m:=4) (n:=2) x+front z)) (front (m:=4) (n:=2) x) := by
  have C : front (n:=4+f) (Fin.append c z)=c := funext (Fin.append_left c z)
  have Z : back (m:=f*16) (Fin.append c z)=z := funext (Fin.append_right c z)
  constructor
  · ext x
    change (_≠0 ∧ _≠0 ∧ _≠0 ∧ _=0) ↔ _
    simp only [scalar,value,rel,C,Z,read,Bool.false_eq_true,ite_false,ite_true,add_zero,add_eq_zero_iff_eq_neg,
      twoEndpointFiber,Set.mem_ofPred_eq]
  · intro x
    rw [family_D]
    simp only [twist,value,C,Z,read,ite_true]

end DimensionGrowth.QuaternaryFiniteTwists
