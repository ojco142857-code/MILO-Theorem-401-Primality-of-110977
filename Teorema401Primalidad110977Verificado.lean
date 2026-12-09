import Teorema401Primalidad110977
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Logro Matemático #06 — Teorema #401 de MILO (`prime_110977`) — Módulo Verificado

Contiene el Teorema #401 puro (`prime_110977`) junto con cuatro motores estructurales
y el Teorema Maestro que conectan la primalidad de `110977` con su papel exacto en el
Bloque 4 del Código #3 del Nivel 3 (`N3`, 34 clases alcanzables, `943.296` parejas):

1. Motor 1 (`certificado_lucas_pratt_y_criba_110977`): criba exhaustiva hasta `333`
   (`67` primos con restos no nulos) y certificado de Lucas–Pratt con `g = 5` sobre
   `110977 - 1 = 110976 = 2^7 * 3 * 17^2`.
2. Motor 2 (`descomposicion_gaussiana_y_anillo_cociente_110977`): `110977 = 96^2 + 319^2`,
   raíz explícita `ι₀ = 35833` de `-1`, `2⁻¹ = 55489`, isomorfismo CRT
   `𝔽_{110977}[X]/(X² + 1) ≅ 𝔽_{110977} × 𝔽_{110977}`, norma unitaria de `h661_110977`,
   cuarto de período `(0, 1)` y semiperíodo `(-1, 0)`.
3. Motor 3 (`reduccion_mod_110977` y `necesidad_hipotesis_y_unidad_110977`): reducción
   bilineal exacta bajo `U ≠ 0 ∧ V ≠ 0`, identidades de norma cruzada, contraejemplos
   formales de necesidad y caracterización del círculo unitario.
4. Motor 4 (`aplicacion_treinta_y_cuatro_clases_bloque4_110977`): evaluación de las `34`
   clases alcanzables `d_k = 816 k + 2`, simetría de cuarto de período `k ↦ k + 17` y
   reducción bilineal uniforme sobre las `943.296` parejas del Bloque 4.
-/

namespace MILO.Teorema401

instance instFactPrime110977 : Fact (Nat.Prime 110977) := ⟨prime_110977⟩

abbrev GZ110977 := ZMod 110977 × ZMod 110977

def gm110977 (z w : GZ110977) : GZ110977 :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

def gpBinAux110977 : ℕ → GZ110977 → ℕ → GZ110977 → GZ110977
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
      if e = 0 then acc
      else gpBinAux110977 fuel (gm110977 b b) (e / 2)
             (if e % 2 = 1 then gm110977 acc b else acc)

def gp110977 (z : GZ110977) (e : ℕ) : GZ110977 :=
  gpBinAux110977 16 z e (1, 0)

def h661_110977 : GZ110977 := (28045, 15108)

def primosHasta333 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
   157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233,
   239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331]

/-- Motor 1: Doble certificación de primalidad (criba hasta `333` con los `67` primos
    y certificado de Lucas–Pratt con menor raíz primitiva `g = 5`). -/
theorem certificado_lucas_pratt_y_criba_110977 :
    (333 ^ 2 < 110977 ∧ 110977 < 334 ^ 2) ∧
    primosHasta333.length = 67 ∧
    (∀ p ∈ primosHasta333, 110977 % p ≠ 0) ∧
    (110977 - 1 = 2 ^ 7 * 3 * 17 ^ 2) ∧
    ((5 : ZMod 110977) ^ 110976 = 1) ∧
    ((5 : ZMod 110977) ^ 55488 = 110976 ∧ (5 : ZMod 110977) ^ 55488 ≠ 1) ∧
    ((5 : ZMod 110977) ^ 36992 = 94390 ∧ (5 : ZMod 110977) ^ 36992 ≠ 1) ∧
    ((5 : ZMod 110977) ^ 6528 = 1789 ∧ (5 : ZMod 110977) ^ 6528 ≠ 1) := by
  have h8 : (5 : ZMod 110977) ^ 8 = 57694 := by decide
  have h64 : (5 : ZMod 110977) ^ 64 = 83106 := by
    have : (5 : ZMod 110977) ^ 64 = ((5 : ZMod 110977) ^ 8) ^ 8 := by rw [← pow_mul]
    rw [this, h8]; decide
  have h128 : (5 : ZMod 110977) ^ 128 = 64618 := by
    have : (5 : ZMod 110977) ^ 128 = ((5 : ZMod 110977) ^ 64) ^ 2 := by rw [← pow_mul]
    rw [this, h64]; decide
  have h192 : (5 : ZMod 110977) ^ 192 = 77455 := by
    have : (5 : ZMod 110977) ^ 192 = ((5 : ZMod 110977) ^ 64) ^ 3 := by rw [← pow_mul]
    rw [this, h64]; decide
  have h384 : (5 : ZMod 110977) ^ 384 = 82359 := by
    have : (5 : ZMod 110977) ^ 384 = ((5 : ZMod 110977) ^ 192) ^ 2 := by rw [← pow_mul]
    rw [this, h192]; decide
  have h2176 : (5 : ZMod 110977) ^ 2176 = 75973 := by
    have : (5 : ZMod 110977) ^ 2176 = ((5 : ZMod 110977) ^ 128) ^ 17 := by rw [← pow_mul]
    rw [this, h128]; decide
  have h3264 : (5 : ZMod 110977) ^ 3264 = 86688 := by
    have : (5 : ZMod 110977) ^ 3264 = ((5 : ZMod 110977) ^ 192) ^ 17 := by rw [← pow_mul]
    rw [this, h192]; decide
  have h6528 : (5 : ZMod 110977) ^ 6528 = 1789 := by
    have : (5 : ZMod 110977) ^ 6528 = ((5 : ZMod 110977) ^ 384) ^ 17 := by rw [← pow_mul]
    rw [this, h384]; decide
  have h36992 : (5 : ZMod 110977) ^ 36992 = 94390 := by
    have : (5 : ZMod 110977) ^ 36992 = ((5 : ZMod 110977) ^ 2176) ^ 17 := by rw [← pow_mul]
    rw [this, h2176]; decide
  have h55488 : (5 : ZMod 110977) ^ 55488 = 110976 := by
    have : (5 : ZMod 110977) ^ 55488 = ((5 : ZMod 110977) ^ 3264) ^ 17 := by rw [← pow_mul]
    rw [this, h3264]; decide
  have h110976 : (5 : ZMod 110977) ^ 110976 = 1 := by
    have : (5 : ZMod 110977) ^ 110976 = ((5 : ZMod 110977) ^ 55488) ^ 2 := by rw [← pow_mul]
    rw [this, h55488]; decide
  refine ⟨by norm_num, by decide, by decide, by norm_num, h110976,
    ⟨h55488, by rw [h55488]; decide⟩,
    ⟨h36992, by rw [h36992]; decide⟩,
    ⟨h6528, by rw [h6528]; decide⟩⟩

/-- Motor 2: Descomposición gaussiana `110977 = 96^2 + 319^2`, raíz explícita
    `ι₀ = 35833` de `-1`, isomorfismo CRT y norma/período de `h661_110977`. -/
theorem descomposicion_gaussiana_y_anillo_cociente_110977 :
    (96 ^ 2 + 319 ^ 2 = 110977 ∧ 110977 % 4 = 1) ∧
    (2 * 55489 = 110977 + 1 ∧ (2 : ZMod 110977) * 55489 = 1) ∧
    (35833 ^ 2 + 1 = 11570 * 110977 ∧ (35833 : ZMod 110977) ^ 2 = -1) ∧
    (∀ u v U V : ZMod 110977,
      let z := gm110977 (u, v) (U, V)
      z.1 + 35833 * z.2 = (u + 35833 * v) * (U + 35833 * V) ∧
      z.1 - 35833 * z.2 = (u - 35833 * v) * (U - 35833 * V) ∧
      u ^ 2 + v ^ 2 = (u + 35833 * v) * (u - 35833 * v)) ∧
    (h661_110977.1 ^ 2 + h661_110977.2 ^ 2 = 1 ∧
      gp110977 h661_110977 13872 = (0, 1) ∧
      gp110977 h661_110977 27744 = (110976, 0)) := by
  have hiota : (35833 : ZMod 110977) ^ 2 = -1 := by decide
  refine ⟨by norm_num, ⟨by norm_num, by decide⟩, ⟨by norm_num, hiota⟩, ?_, by decide⟩
  intro u v U V
  dsimp only [gm110977]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-v * V) * hiota
  · linear_combination (-v * V) * hiota
  · linear_combination (v ^ 2) * hiota

/-- Motor 3a: Reducción bilineal exacta sobre el cuerpo finito `𝔽_{110977}`. -/
theorem reduccion_mod_110977
    (u v U V : ZMod 110977) (hU : U ≠ 0) (hV : V ≠ 0) :
    let D := v * U + u * V
    let Dp := v * U - u * V
    (D = Dp ∨ D + Dp = 0) ↔ (u = 0 ∨ v = 0) := by
  have h2ne : (2 : ZMod 110977) ≠ 0 := by decide
  intro D Dp
  constructor
  · rintro (heq | hsum)
    · left
      have h1 : (2 : ZMod 110977) * (u * V) = 0 := by
        have : D - Dp = 0 := sub_eq_zero.mpr heq
        linear_combination this
      have h2 : u * V = 0 := (mul_eq_zero.mp h1).resolve_left h2ne
      exact (mul_eq_zero.mp h2).resolve_right hV
    · right
      have h1 : (2 : ZMod 110977) * (v * U) = 0 := by linear_combination hsum
      have h2 : v * U = 0 := (mul_eq_zero.mp h1).resolve_left h2ne
      exact (mul_eq_zero.mp h2).resolve_right hU
  · rintro (hu | hv)
    · left; simp [D, Dp, hu]
    · right; simp [D, Dp, hv]

/-- Motor 3b: Identidades de norma cruzada, necesidad formal de `U ≠ 0` y `V ≠ 0`
    y caracterización completa de los cuatro puntos triviales del círculo unitario. -/
theorem necesidad_hipotesis_y_unidad_110977 :
    (∀ u v U V : ZMod 110977,
      (v * U + u * V) ^ 2 + (u * U - v * V) ^ 2 = (u ^ 2 + v ^ 2) * (U ^ 2 + V ^ 2) ∧
      (v * U - u * V) ^ 2 + (u * U + v * V) ^ 2 = (u ^ 2 + v ^ 2) * (U ^ 2 + V ^ 2)) ∧
    (∃ u v U V : ZMod 110977, U ≠ 0 ∧ V = 0 ∧
      (v * U + u * V = v * U - u * V) ∧ u ≠ 0 ∧ v ≠ 0) ∧
    (∃ u v U V : ZMod 110977, U = 0 ∧ V ≠ 0 ∧
      ((v * U + u * V) + (v * U - u * V) = 0) ∧ u ≠ 0 ∧ v ≠ 0) ∧
    (∀ u v : ZMod 110977, u ^ 2 + v ^ 2 = 1 →
      ((u = 0 ∨ v = 0) ↔
        (u = 1 ∧ v = 0) ∨ (u = -1 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = -1))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v U V; constructor <;> ring
  · refine ⟨1, 1, 1, 0, by decide, rfl, by decide, by decide, by decide⟩
  · refine ⟨1, 1, 0, 1, rfl, by decide, by decide, by decide, by decide⟩
  · intro u v hnorm
    constructor
    · rintro (hu | hv)
      · have hv2 : (v - 1) * (v + 1) = 0 := by
          have : v ^ 2 = 1 := by simpa [hu] using hnorm
          linear_combination this
        rcases mul_eq_zero.mp hv2 with h1 | h2
        · right; right; left
          exact ⟨hu, sub_eq_zero.mp h1⟩
        · right; right; right
          exact ⟨hu, eq_neg_of_add_eq_zero_left h2⟩
      · have hu2 : (u - 1) * (u + 1) = 0 := by
          have : u ^ 2 = 1 := by simpa [hv] using hnorm
          linear_combination this
        rcases mul_eq_zero.mp hu2 with h1 | h2
        · left
          exact ⟨sub_eq_zero.mp h1, hv⟩
        · right; left
          exact ⟨eq_neg_of_add_eq_zero_left h2, hv⟩
    · rintro (⟨_, hv⟩ | ⟨_, hv⟩ | ⟨hu, _⟩ | ⟨hu, _⟩)
      · exact Or.inr hv
      · exact Or.inr hv
      · exact Or.inl hu
      · exact Or.inl hu

/-- Motor 4: Aplicación directa a las `34` clases alcanzables `d_k = 816 k + 2` de
    `h661_110977` en el Bloque 4 del Código #3 (`943.296` parejas) y simetría `k ↦ k + 17`. -/
theorem aplicacion_treinta_y_cuatro_clases_bloque4_110977 :
    (Nat.gcd 4080 27744 = 816 ∧ 27744 / 816 = 34 ∧ 34 * 27744 = 943296) ∧
    (∀ k : Fin 34,
      let z := gp110977 h661_110977 (816 * k.val + 2)
      z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ z.1 ^ 2 + z.2 ^ 2 = 1) ∧
    (∀ k : Fin 17,
      let z := gp110977 h661_110977 (816 * k.val + 2)
      gp110977 h661_110977 (816 * (k.val + 17) + 2) = (-z.2, z.1)) ∧
    (∀ k : Fin 34, ∀ u v : ZMod 110977,
      let UV := gp110977 h661_110977 (816 * k.val + 2)
      let D := v * UV.1 + u * UV.2
      let Dp := v * UV.1 - u * UV.2
      (D = Dp ∨ D + Dp = 0) ↔ (u = 0 ∨ v = 0)) := by
  have hclases : ∀ k : Fin 34,
      let z := gp110977 h661_110977 (816 * k.val + 2)
      z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ z.1 ^ 2 + z.2 ^ 2 = 1 := by decide
  have hsym : ∀ k : Fin 17,
      let z := gp110977 h661_110977 (816 * k.val + 2)
      gp110977 h661_110977 (816 * (k.val + 17) + 2) = (-z.2, z.1) := by decide
  refine ⟨by decide, hclases, hsym, ?_⟩
  intro k u v
  obtain ⟨hU, hV, _⟩ := hclases k
  exact reduccion_mod_110977 u v _ _ hU hV

/-- Teorema Maestro del Logro #06 (Teorema #401): unifica `prime_110977` con los
    cuatro motores estructurales en `𝔽_{110977}` y las `34` clases del Bloque 4. -/
theorem teorema_401_maestro_primalidad_y_reduccion_110977 :
    Nat.Prime 110977 ∧
    ((5 : ZMod 110977) ^ 110976 = 1 ∧ (5 : ZMod 110977) ^ 55488 ≠ 1 ∧
     (5 : ZMod 110977) ^ 36992 ≠ 1 ∧ (5 : ZMod 110977) ^ 6528 ≠ 1) ∧
    (96 ^ 2 + 319 ^ 2 = 110977 ∧ (35833 : ZMod 110977) ^ 2 = -1) ∧
    (∀ k : Fin 34, ∀ u v : ZMod 110977,
      let UV := gp110977 h661_110977 (816 * k.val + 2)
      let D := v * UV.1 + u * UV.2
      let Dp := v * UV.1 - u * UV.2
      (D = Dp ∨ D + Dp = 0) ↔ (u = 0 ∨ v = 0)) := by
  have hm1 := certificado_lucas_pratt_y_criba_110977
  have hm2 := descomposicion_gaussiana_y_anillo_cociente_110977
  have hm4 := aplicacion_treinta_y_cuatro_clases_bloque4_110977
  exact ⟨prime_110977, ⟨hm1.2.2.2.2.1, hm1.2.2.2.2.2.1.2, hm1.2.2.2.2.2.2.1.2,
    hm1.2.2.2.2.2.2.2.2⟩, ⟨hm2.1.1, hm2.2.2.1.2⟩, hm4.2.2.2⟩

#print axioms prime_110977
#print axioms certificado_lucas_pratt_y_criba_110977
#print axioms descomposicion_gaussiana_y_anillo_cociente_110977
#print axioms reduccion_mod_110977
#print axioms necesidad_hipotesis_y_unidad_110977
#print axioms aplicacion_treinta_y_cuatro_clases_bloque4_110977
#print axioms teorema_401_maestro_primalidad_y_reduccion_110977

end MILO.Teorema401
