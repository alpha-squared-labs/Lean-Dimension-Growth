/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.Endpoints.QuadricEndpointFactorTests

/-! An integer incidence for a coefficient of a product of marked
endpoint factors. The individual factors are geometric. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.EndpointFactorFrame
variable {n s m : ℕ}

abbrev ProductSlots (n s m : ℕ) := Option (Fin m × Slots n s)
abbrev productLength (n s m : ℕ) := Fintype.card (ProductSlots n s m)
def idx (n s m : ℕ) := Fintype.equivFin (ProductSlots n s m)
def readRow {R : Type} (v : Vec R (productLength n s m)) (b : Fin m) (u : Slots n s) :=
  v (idx n s m (some (b,u)))

def productCoeff {R : Type} [CommRing R] (d : Fin n →₀ ℕ) (w : Fin m → Vec R n) :=
  (∏ b, ∑ j, C (w b j) * X j : Poly R n).coeff d

theorem productCoeff_map {R L : Type} [CommRing R] [CommRing L] (φ : R →+* L)
    (d : Fin n →₀ ℕ) (w : Fin m → Vec R n) :
    φ (productCoeff d w) = productCoeff d (fun b ↦ φ ∘ w b) := by
  simp [productCoeff,←coeff_map]

def productEquations (c : Fin m → Chart n s) (i : Fin n) (d : Fin n →₀ ℕ) :
    List (Poly ℤ (FlagParameters n + productLength n s m)) :=
  let p := FlagParameters n
  let q := productLength n s m
  let t : Vec (Poly ℤ (p+q)) p := X ∘ Fin.castAdd q
  let z : Vec (Poly ℤ (p+q)) q := X ∘ Fin.natAdd p
  (z (idx n s m none) - productCoeff d (fun b ↦ normal (readRow z b))) ::
    Finset.univ.toList.map (fun u : Fin m × Test n s ↦ test (flagCubicModel t) (c u.1) i (readRow z u.1) u.2)

def productOpen (c : Fin m → Chart n s) : List (Poly ℤ (FlagParameters n + productLength n s m)) :=
  Finset.univ.toList.map (fun b ↦ nonvanish (c b) (readRow (X ∘ Fin.natAdd (FlagParameters n)) b))

theorem productIncidence {k : Type} [Field k] (c : Fin m → Chart n s) (i : Fin n) (d : Fin n →₀ ℕ)
    (t : Vec k (FlagParameters n)) (z : Vec k (productLength n s m)) :
    z ∈ incidenceFibre (productEquations c i d) (productOpen c) t ↔
      z (idx n s m none) = productCoeff d (fun b ↦ normal (readRow z b)) ∧
        (∀ b u, test (flagCubicModel t) (c b) i (readRow z b) u = 0) ∧ ∀ b, nonvanish (c b) (readRow z b) ≠ 0 := by
  let φ := eval₂Hom (Int.castRingHom k) (Fin.append t z)
  let q := productLength n s m
  let T : Vec (Poly ℤ (FlagParameters n+q)) (FlagParameters n) := X ∘ Fin.castAdd q
  let W : Vec (Poly ℤ (FlagParameters n+q)) q := X ∘ Fin.natAdd (FlagParameters n)
  have tp : φ ∘ T = t := by ext j; simp [φ,T,q]
  have zp : φ ∘ W = z := by ext j; simp [φ,W]
  have row (b : Fin m) : φ ∘ readRow W b = readRow z b := funext fun u ↦ congrFun zp _
  have norm (b : Fin m) : φ ∘ normal (readRow W b) = normal (readRow z b) :=
    funext fun j ↦ congrFun (row b) _
  change ((∀ f∈productEquations c i d,φ f=0) ∧ ∀ f∈productOpen c,φ f≠0) ↔ _
  simp only [productEquations,productOpen,List.forall_mem_cons,List.forall_mem_map,
    Finset.mem_toList,Finset.mem_univ,true_implies,Prod.forall]
  change ((φ (W _ - productCoeff d (fun b ↦ normal (readRow W b))) = 0 ∧
    (∀ b u,φ (test (flagCubicModel T) (c b) i (readRow W b) u)=0)) ∧
      (∀ b,φ (nonvanish (c b) (readRow W b))≠0)) ↔ _
  simp only [map_sub,productCoeff_map,norm,show φ (W (idx n s m none)) = z _ from congrFun zp _,
    sub_eq_zero,test_map,flagCubicModel_map,tp,row,nonvanish_map,and_assoc]

theorem productCoordinate_finite {k : Type} [Field k] [CharZero k] (c : Fin m → Chart n s)
    (i : Fin n) (d : Fin n →₀ ℕ) (t : Vec k (FlagParameters n)) (hom : (flagCubicModel t).IsHomogeneous 3)
    (full : effective (flagCubicModel t) = n) (width : s+3=n) (seven : s=7)
    (finite : (quadricEndpointFactorChart (flagCubicModel t) i).Finite) :
    ((fun z : Vec k (productLength n s m) ↦ z (idx n s m none)) ''
      incidenceFibre (productEquations c i d) (productOpen c) t).Finite := by
  let W := quadricEndpointFactorChart (flagCubicModel t) i
  let _ : Fintype W := finite.fintype
  apply (Set.finite_range (fun w : Fin m → W ↦ productCoeff d (fun b ↦ (w b).val))).subset
  rintro x ⟨z,mem,rfl⟩
  obtain ⟨eq,tests,opens⟩ := (productIncidence c i d t z).mp mem
  exact ⟨fun b ↦ ⟨_,toChart hom full width seven (c b) i (readRow z b) (tests b) (opens b)⟩,eq.symm⟩

theorem productCoordinate_mem {k : Type} [Field k] (i : Fin n) (d : Fin n →₀ ℕ)
    (t : Vec k (FlagParameters n)) (w : Fin m → Vec k n)
    (realized : ∀ b, ∃ (c : Chart n s) (z : Slots n s → k), normal z = w b ∧
      (∀ u, test (flagCubicModel t) c i z u = 0) ∧ nonvanish c z ≠ 0) :
    ∃ c : Fin m → Chart n s, productCoeff d w ∈ (fun z : Vec k (productLength n s m) ↦ z (idx n s m none)) ''
      incidenceFibre (productEquations c i d) (productOpen c) t := by
  choose c z normalZ testZ openZ using realized
  let pack' := fun u : ProductSlots n s m ↦ u.elim (productCoeff d w) (fun v ↦ z v.1 v.2)
  let point := pack' ∘ (idx n s m).symm
  have val : point (idx n s m none) = productCoeff d w := by simp [point,pack']
  have rows (b) : readRow point b = z b := funext fun u ↦ by simp [readRow,point,pack']
  refine ⟨c,point,(productIncidence c i d t point).mpr ?_,val⟩
  simp only [rows,normalZ,val,true_and]
  exact ⟨testZ,openZ⟩

end DimensionGrowth.EndpointFactorFrame
