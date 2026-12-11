/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryEndpointModels
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.SingleZeroEndpoint
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimensionStrata
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.LargeFibres
import TauCeti.Algebra.MvPolynomial.Degrees

/-! Bounded-complexity strata in the original displacement and output.
The two endpoints x,y and two free scalars parametrize the entire graph
by p=y-x and v=-b H(x)-r H(y). -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {t f : ℕ}

def twoEndpointFamily (M : NormalForms k t f) : Set (Vec k ((t+f)+(t+2))) :=
  joint (fun z ↦ twoEndpointFiber M (front z) (back z))

def fullEndpointFamily (M : NormalForms k t f) : Set (Vec k ((t+f)+(t+2))) :=
  joint (fun z ↦ fullEndpointFiber M (front z) (back z))

private def endpointFamilyChart (M : NormalForms k t f) (q : Option (Fin f × Fin f)) : Chart k ((t+f)+(t+2)) :=
  let z : Vec (Poly k ((t+f)+(t+2))) ((t+f)+(t+2)) := X
  let p : Fin t → _ := front (front z : Vec _ (t+f))
  let x : Fin t → _ := front (back z : Vec _ (t+2))
  let v : Fin f → _ := back (front z : Vec _ (t+f))
  let a : Fin 2 → _ := back (back z : Vec _ (t+2))
  let u h := aeval x (M.outputs h)
  let w h := aeval (x+p) (M.outputs h)
  let tests := match q with
    | none => []
    | some (i,j) => [u i,w j]
  ⟨List.ofFn (fun h ↦ a 0 * u h + a 1 * w h + v h),a 0 :: a 1 :: (a 0+a 1) :: tests⟩

private theorem endpointFamilyChart_mem (M : NormalForms k t f) (q : Option (Fin f × Fin f))
    (p : Vec k t) (v : Vec k f) (x : Vec k t) (a : Vec k 2) :
    Fin.append (Fin.append p v) (Fin.append x a) ∈ (endpointFamilyChart M q).carrier ↔
      a 0 • M.mapValue x + a 1 • M.mapValue (x+p) = -v ∧ a 0 * a 1 * (a 0+a 1) ≠ 0 ∧
      match q with
      | none => True
      | some (i,j) => M.mapValue x i ≠ 0 ∧ M.mapValue (x+p) j ≠ 0 := by
  let z := Fin.append (Fin.append p v) (Fin.append x a)
  let Xs : Fin t → Poly k ((t+f)+(t+2)) := fun h ↦ X ((h.castAdd 2).natAdd (t+f))
  let Ps : Fin t → Poly k ((t+f)+(t+2)) := fun h ↦ X ((h.castAdd f).castAdd (t+2))
  have val (u : Fin t → Poly k ((t+f)+(t+2))) (q : Vec k t) (eq : ∀ h, eval z (u h) = q h)
      (g : Poly k t) : eval z (aeval u g) = eval q g := by
    change aeval (R := k) z (aeval u g) = _
    rw [comp_aeval_apply,aeval_eq_eval]
    exact congrArg (fun w : Vec k t ↦ eval w g) (funext eq)
  have hx := val Xs x (by intro h; simp [z,Xs])
  have hxp := val (Xs+Ps) (x+p) (by intro h; simp [z,Xs,Ps])
  change (∀ g ∈ List.ofFn (fun h ↦ _ * aeval Xs (M.outputs h) + _ * aeval (Xs+Ps) (M.outputs h) + _),
    eval z g = 0) ∧ (∀ g ∈ _ :: _ :: _ :: (match q with
      | none => []
      | some (i,j) => [aeval Xs (M.outputs i),aeval (Xs+Ps) (M.outputs j)]), eval z g ≠ 0) ↔ _
  cases q <;> simp only [List.forall_mem_ofFn_iff,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true,map_add,map_mul,eval_X,Fin.append_left,Fin.append_right,hx,hxp,z,front,back,
    funext_iff,NormalForms.mapValue,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.neg_apply,
    add_eq_zero_iff_eq_neg,mul_ne_zero_iff]
  all_goals tauto

private theorem endpointFamilyChart_bounded (M : NormalForms k t f) (q : Option (Fin f × Fin f)) :
    (endpointFamilyChart M q).bounded (f+5) := by
  let Xs : Fin t → Poly k ((t+f)+(t+2)) := fun h ↦ X ((h.castAdd 2).natAdd (t+f))
  let Ps : Fin t → Poly k ((t+f)+(t+2)) := fun h ↦ X ((h.castAdd f).castAdd (t+2))
  have ds (h) : (Xs h).totalDegree ≤ 1 := (totalDegree_X ..).le
  have dp (h) : ((Xs+Ps) h).totalDegree ≤ 1 := (totalDegree_add ..).trans (max_le (ds h) (totalDegree_X ..).le)
  have dq (u : Fin t → Poly k ((t+f)+(t+2))) (d : ∀ h, (u h).totalDegree ≤ 1) (h : Fin f) :
      (aeval u (M.outputs h)).totalDegree ≤ 2 :=
    (totalDegree_aeval_le (D := 1) (M.outputs h) (fun l _ ↦ d l)).trans
      (by simpa only [mul_one] using (M.quadratic h).totalDegree_le)
  refine ⟨by cases q <;> simp [endpointFamilyChart],?_⟩
  intro g hg
  simp only [endpointFamilyChart,List.mem_append,List.mem_ofFn,List.mem_cons] at hg
  rcases hg with ⟨h,rfl⟩ | rfl | rfl | rfl | rest
  · apply (totalDegree_add ..).trans
    apply max_le _ ((totalDegree_X ..).le.trans (by omega))
    apply (totalDegree_add ..).trans
    exact max_le ((totalDegree_mul ..).trans ((Nat.add_le_add (totalDegree_X ..).le (dq Xs ds h)).trans (by omega)))
      ((totalDegree_mul ..).trans ((Nat.add_le_add (totalDegree_X ..).le (dq (Xs+Ps) dp h)).trans (by omega)))
  · exact (totalDegree_X ..).le.trans (by omega)
  · exact (totalDegree_X ..).le.trans (by omega)
  · exact (totalDegree_add ..).trans (max_le ((totalDegree_X ..).le.trans (by omega))
      ((totalDegree_X ..).le.trans (by omega)))
  · cases q with
    | none => exact (List.not_mem_nil rest).elim
    | some ij =>
      rcases List.mem_cons.mp rest with rfl | last
      · exact (dq Xs ds ij.1).trans (by omega)
      · obtain rfl := List.mem_singleton.mp last
        exact (dq (Xs+Ps) dp ij.2).trans (by omega)

/-- A single bound before the field and all quadratic coefficients. -/
theorem twoEndpointFamily_complexity (t f : ℕ) :
    ∃ b, ∀ (k : Type) [Field k] (M : NormalForms k t f), complexity (twoEndpointFamily M) b := by
  let n := (t+f)+(t+2)
  refine ⟨n + f*(n + f*(n+(f+5)+1)),fun k _ M ↦ ?_⟩
  have eq : twoEndpointFamily M = ⋃ i, ⋃ j, (endpointFamilyChart M (some (i,j))).carrier := by
    ext z
    let pv : Vec k (t+f) := front z
    let xa : Vec k (t+2) := back z
    let p : Vec k t := front pv
    let v : Vec k f := back pv
    let x : Vec k t := front xa
    let a : Vec k 2 := back xa
    have parts : z = Fin.append (Fin.append p v) (Fin.append x a) := by
      rw [show Fin.append p v = pv from Fin.append_castAdd_natAdd,
        show Fin.append x a = xa from Fin.append_castAdd_natAdd]
      exact Fin.append_castAdd_natAdd.symm
    change (a 0 * a 1 * (a 0+a 1) ≠ 0 ∧ M.mapValue x ≠ 0 ∧ M.mapValue (x+p) ≠ 0 ∧
      a 0 • M.mapValue x + a 1 • M.mapValue (x+p) = -v) ↔ _
    conv_rhs => rw [parts]
    simp only [Set.mem_iUnion,endpointFamilyChart_mem,Function.ne_iff,Pi.zero_apply]
    grind
  rw [eq]
  exact complexity_iUnion_fin _ fun i ↦ complexity_iUnion_fin _ fun j ↦
    Chart.complexity_carrier (endpointFamilyChart_bounded M (some (i,j)))

/-- With both endpoint outputs allowed to vanish a single chart suffices. -/
theorem fullEndpointFamily_complexity (M : NormalForms k t f) :
    complexity (fullEndpointFamily M) ((t+f)+(t+2)+(f+5)+1) := by
  have eq : fullEndpointFamily M = (endpointFamilyChart M none).carrier := by
    ext z
    let pv := (front z : Vec k (t+f))
    let xa := (back z : Vec k (t+2))
    have parts : Fin.append (Fin.append (front pv : Vec k t) (back pv : Vec k f))
        (Fin.append (front xa : Vec k t) (back xa : Vec k 2)) = z := by
      rw [show Fin.append (front pv : Vec k t) (back pv : Vec k f) = pv from Fin.append_castAdd_natAdd,
        show Fin.append (front xa : Vec k t) (back xa : Vec k 2) = xa from Fin.append_castAdd_natAdd]
      exact Fin.append_castAdd_natAdd
    change _ ∧ _ ↔ _
    conv_rhs => rw [←parts,endpointFamilyChart_mem]
    exact ⟨fun h ↦ ⟨h.2,h.1,trivial⟩,fun h ↦ ⟨h.2.1,h.1⟩⟩
  exact eq ▸ Chart.complexity_carrier (endpointFamilyChart_bounded M none)

/-- The entire incidence has dimension at most 2t+2, even before its
endpoint restrictions. -/
theorem fullEndpointFamily_dimension [Infinite k] (M : NormalForms k t f) :
    dimAtMost (fullEndpointFamily M) ((t+t+2:ℕ):ℤ) := by
  let Xs : Fin t → Poly k ((t+t)+2) := fun j ↦ X ((j.castAdd t).castAdd 2)
  let Ys : Fin t → Poly k ((t+t)+2) := fun j ↦ X ((j.natAdd t).castAdd 2)
  let A : Fin 2 → Poly k ((t+t)+2) := fun j ↦ X (j.natAdd (t+t))
  let V (i : Fin f) := -(A 0 * aeval Xs (M.outputs i) + A 1 * aeval Ys (M.outputs i))
  let G := Fin.append (Fin.append (Ys-Xs) V) (Fin.append Xs A)
  apply dimAtMost_subset (T := parametrizedImage Set.univ G)
  · intro z hz
    let pv : Vec k (t+f) := front z
    let xa : Vec k (t+2) := back z
    let p : Vec k t := front pv
    let x : Vec k t := front xa
    let a : Vec k 2 := back xa
    let w := Fin.append (Fin.append x (x+p)) a
    have val (u : Fin t → Poly k ((t+t)+2)) (q : Vec k t) (hu : ∀ j, eval w (u j) = q j)
        (g : Poly k t) : eval w (aeval u g) = eval q g := by
      change aeval (R := k) w (aeval u g) = _
      rw [comp_aeval_apply,aeval_eq_eval]
      exact congrArg (fun v : Vec k t ↦ eval v g) (funext hu)
    have hx := val Xs x (by intro j; simp [Xs,w])
    have hy := val Ys (x+p) (by intro j; simp [Ys,w,-Fin.natAdd_eq_addNat])
    refine ⟨Fin.append x (x+p),Set.mem_univ _,a,?_⟩
    change (fun j ↦ eval w (G j)) = z
    funext j
    cases j using Fin.addCases with
    | left j =>
      cases j using Fin.addCases with
      | left i => simp [G,Ys,Xs,w,p,pv,front,-Fin.natAdd_eq_addNat]
      | right i =>
        have eq := congrFun hz.2 i
        change a 0 * eval x (M.outputs i) + a 1 * eval (x+p) (M.outputs i) =
          -z ((i.natAdd t).castAdd (t+2)) at eq
        simpa only [G,Fin.append_left,Fin.append_right,V,map_neg,map_add,map_mul,hx,hy,A,eval_X,
          w,neg_eq_iff_eq_neg] using eq
    | right j =>
      cases j using Fin.addCases with
      | left i => simp [G,Xs,w,x,xa,front,back]
      | right i => simp [G,A,w,a,xa,back]
  · apply dimAtMost_of_affineDim_le
    have dim := parametrizedImage_dimension (Set.univ : Set (Vec k (t+t))) G
    simpa only [affineDim_univ,Nat.cast_add,Nat.cast_ofNat] using dim

theorem twoEndpointFamily_dimension [Infinite k] (M : NormalForms k t f) :
    dimAtMost (twoEndpointFamily M) ((t+t+2:ℕ):ℤ) :=
  dimAtMost_subset (S := twoEndpointFamily M) (T := fullEndpointFamily M)
    (fun _ hz ↦ ⟨hz.1,hz.2.2.2⟩) (fullEndpointFamily_dimension M)

end DimensionGrowth
