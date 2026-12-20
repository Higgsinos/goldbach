import Second.Frames.MiddlePrefixHighReadBundle04
import Second.Frames.MiddlePrefixRead

/-! A balanced reader for the 7450 certified prefix tickets.  Each leaf
uses exactly one verified block.  The zero extension is valid and every
requested index and quotient endpoint is checked in the price certificate. -/
namespace Second.Frames.MiddlePrefixHigh
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

private structure Reader where
  get : ℕ → PrefixTicket
  valid : ∀ i, (get i).valid

private def leaf (start : ℕ) (rs : List PrefixTicket) (hv : ∀ r∈rs, r.valid) : Reader :=
  ⟨fun i => PrefixTicket.readAt rs.toArray (i-start), fun i => PrefixTicket.readAt_valid hv _⟩

private def branch (cut : ℕ) (left right : Reader) : Reader :=
  ⟨fun i => if i < cut then left.get i else right.get i, by
    intro i
    split
    · exact left.valid _
    · exact right.valid _⟩

private def part000_013 : Reader :=
  (branch 351 (branch 151 (branch 51 (leaf 1 block000 block000_valid) (branch 101 (leaf 51 block001 block001_valid) (leaf 101 block002 block002_valid))) (branch 251 (branch 201 (leaf 151 block003 block003_valid) (leaf 201 block004 block004_valid)) (branch 301 (leaf 251 block005 block005_valid) (leaf 301 block006 block006_valid)))) (branch 501 (branch 401 (leaf 351 block007 block007_valid) (branch 451 (leaf 401 block008 block008_valid) (leaf 451 block009 block009_valid))) (branch 601 (branch 551 (leaf 501 block010 block010_valid) (leaf 551 block011 block011_valid)) (branch 651 (leaf 601 block012 block012_valid) (leaf 651 block013 block013_valid)))))

private def part014_028 : Reader :=
  (branch 1051 (branch 851 (branch 751 (leaf 701 block014 block014_valid) (branch 801 (leaf 751 block015 block015_valid) (leaf 801 block016 block016_valid))) (branch 951 (branch 901 (leaf 851 block017 block017_valid) (leaf 901 block018 block018_valid)) (branch 1001 (leaf 951 block019 block019_valid) (leaf 1001 block020 block020_valid)))) (branch 1251 (branch 1151 (branch 1101 (leaf 1051 block021 block021_valid) (leaf 1101 block022 block022_valid)) (branch 1201 (leaf 1151 block023 block023_valid) (leaf 1201 block024 block024_valid))) (branch 1351 (branch 1301 (leaf 1251 block025 block025_valid) (leaf 1301 block026 block026_valid)) (branch 1401 (leaf 1351 block027 block027_valid) (leaf 1401 block028 block028_valid)))))

private def part000_028 : Reader :=
  (branch 701 part000_013 part014_028)

private def part029_042 : Reader :=
  (branch 1801 (branch 1601 (branch 1501 (leaf 1451 block029 block029_valid) (branch 1551 (leaf 1501 block030 block030_valid) (leaf 1551 block031 block031_valid))) (branch 1701 (branch 1651 (leaf 1601 block032 block032_valid) (leaf 1651 block033 block033_valid)) (branch 1751 (leaf 1701 block034 block034_valid) (leaf 1751 block035 block035_valid)))) (branch 1951 (branch 1851 (leaf 1801 block036 block036_valid) (branch 1901 (leaf 1851 block037 block037_valid) (leaf 1901 block038 block038_valid))) (branch 2051 (branch 2001 (leaf 1951 block039 block039_valid) (leaf 2001 block040 block040_valid)) (branch 2101 (leaf 2051 block041 block041_valid) (leaf 2101 block042 block042_valid)))))

private def part043_057 : Reader :=
  (branch 2501 (branch 2301 (branch 2201 (leaf 2151 block043 block043_valid) (branch 2251 (leaf 2201 block044 block044_valid) (leaf 2251 block045 block045_valid))) (branch 2401 (branch 2351 (leaf 2301 block046 block046_valid) (leaf 2351 block047 block047_valid)) (branch 2451 (leaf 2401 block048 block048_valid) (leaf 2451 block049 block049_valid)))) (branch 2701 (branch 2601 (branch 2551 (leaf 2501 block050 block050_valid) (leaf 2551 block051 block051_valid)) (branch 2651 (leaf 2601 block052 block052_valid) (leaf 2651 block053 block053_valid))) (branch 2801 (branch 2751 (leaf 2701 block054 block054_valid) (leaf 2751 block055 block055_valid)) (branch 2851 (leaf 2801 block056 block056_valid) (leaf 2851 block057 block057_valid)))))

private def part029_057 : Reader :=
  (branch 2151 part029_042 part043_057)

private def part000_057 : Reader :=
  (branch 1451 part000_028 part029_057)

private def part058_071 : Reader :=
  (branch 3251 (branch 3051 (branch 2951 (leaf 2901 block058 block058_valid) (branch 3001 (leaf 2951 block059 block059_valid) (leaf 3001 block060 block060_valid))) (branch 3151 (branch 3101 (leaf 3051 block061 block061_valid) (leaf 3101 block062 block062_valid)) (branch 3201 (leaf 3151 block063 block063_valid) (leaf 3201 block064 block064_valid)))) (branch 3401 (branch 3301 (leaf 3251 block065 block065_valid) (branch 3351 (leaf 3301 block066 block066_valid) (leaf 3351 block067 block067_valid))) (branch 3501 (branch 3451 (leaf 3401 block068 block068_valid) (leaf 3451 block069 block069_valid)) (branch 3551 (leaf 3501 block070 block070_valid) (leaf 3551 block071 block071_valid)))))

private def part072_086 : Reader :=
  (branch 3951 (branch 3751 (branch 3651 (leaf 3601 block072 block072_valid) (branch 3701 (leaf 3651 block073 block073_valid) (leaf 3701 block074 block074_valid))) (branch 3851 (branch 3801 (leaf 3751 block075 block075_valid) (leaf 3801 block076 block076_valid)) (branch 3901 (leaf 3851 block077 block077_valid) (leaf 3901 block078 block078_valid)))) (branch 4151 (branch 4051 (branch 4001 (leaf 3951 block079 block079_valid) (leaf 4001 block080 block080_valid)) (branch 4101 (leaf 4051 block081 block081_valid) (leaf 4101 block082 block082_valid))) (branch 4251 (branch 4201 (leaf 4151 block083 block083_valid) (leaf 4201 block084 block084_valid)) (branch 4301 (leaf 4251 block085 block085_valid) (leaf 4301 block086 block086_valid)))))

private def part058_086 : Reader :=
  (branch 3601 part058_071 part072_086)

private def part087_101 : Reader :=
  (branch 4701 (branch 4501 (branch 4401 (leaf 4351 block087 block087_valid) (branch 4451 (leaf 4401 block088 block088_valid) (leaf 4451 block089 block089_valid))) (branch 4601 (branch 4551 (leaf 4501 block090 block090_valid) (leaf 4551 block091 block091_valid)) (branch 4651 (leaf 4601 block092 block092_valid) (leaf 4651 block093 block093_valid)))) (branch 4895 (branch 4801 (branch 4751 (leaf 4701 block094 block094_valid) (leaf 4751 block095 block095_valid)) (branch 4851 (leaf 4801 block096 block096_valid) (leaf 4851 block097 block097_valid))) (branch 4986 (branch 4944 (leaf 4895 block098 block098_valid) (leaf 4944 block099 block099_valid)) (branch 5022 (leaf 4986 block100 block100_valid) (leaf 5022 block101 block101_valid)))))

private def part102_116 : Reader :=
  (branch 5232 (branch 5145 (branch 5088 (leaf 5051 block102 block102_valid) (branch 5119 (leaf 5088 block103 block103_valid) (leaf 5119 block104 block104_valid))) (branch 5192 (branch 5174 (leaf 5145 block105 block105_valid) (leaf 5174 block106 block106_valid)) (branch 5217 (leaf 5192 block107 block107_valid) (leaf 5217 block108 block108_valid)))) (branch 5309 (branch 5271 (branch 5257 (leaf 5232 block109 block109_valid) (leaf 5257 block110 block110_valid)) (branch 5297 (leaf 5271 block111 block111_valid) (leaf 5297 block112 block112_valid))) (branch 5345 (branch 5332 (leaf 5309 block113 block113_valid) (leaf 5332 block114 block114_valid)) (branch 5367 (leaf 5345 block115 block115_valid) (leaf 5367 block116 block116_valid)))))

private def part087_116 : Reader :=
  (branch 5051 part087_101 part102_116)

private def part058_116 : Reader :=
  (branch 4351 part058_086 part087_116)

private def part000_116 : Reader :=
  (branch 2901 part000_057 part058_116)

private def part117_130 : Reader :=
  (branch 5466 (branch 5417 (branch 5392 (leaf 5378 block117 block117_valid) (branch 5405 (leaf 5392 block118 block118_valid) (leaf 5405 block119 block119_valid))) (branch 5440 (branch 5432 (leaf 5417 block120 block120_valid) (leaf 5432 block121 block121_valid)) (branch 5456 (leaf 5440 block122 block122_valid) (leaf 5456 block123 block123_valid)))) (branch 5498 (branch 5473 (leaf 5466 block124 block124_valid) (branch 5489 (leaf 5473 block125 block125_valid) (leaf 5489 block126 block126_valid))) (branch 5518 (branch 5504 (leaf 5498 block127 block127_valid) (leaf 5504 block128 block128_valid)) (branch 5527 (leaf 5518 block129 block129_valid) (leaf 5527 block130 block130_valid)))))

private def part131_145 : Reader :=
  (branch 5592 (branch 5560 (branch 5546 (leaf 5532 block131 block131_valid) (branch 5554 (leaf 5546 block132 block132_valid) (leaf 5554 block133 block133_valid))) (branch 5580 (branch 5572 (leaf 5560 block134 block134_valid) (leaf 5572 block135 block135_valid)) (branch 5584 (leaf 5580 block136 block136_valid) (leaf 5584 block137 block137_valid)))) (branch 5620 (branch 5607 (branch 5601 (leaf 5592 block138 block138_valid) (leaf 5601 block139 block139_valid)) (branch 5610 (leaf 5607 block140 block140_valid) (leaf 5610 block141 block141_valid))) (branch 5631 (branch 5626 (leaf 5620 block142 block142_valid) (leaf 5626 block143 block143_valid)) (branch 5634 (leaf 5631 block144 block144_valid) (leaf 5634 block145 block145_valid)))))

private def part117_145 : Reader :=
  (branch 5532 part117_130 part131_145)

private def part146_160 : Reader :=
  (branch 5680 (branch 5657 (branch 5650 (leaf 5644 block146 block146_valid) (branch 5654 (leaf 5650 block147 block147_valid) (leaf 5654 block148 block148_valid))) (branch 5673 (branch 5667 (leaf 5657 block149 block149_valid) (leaf 5667 block150 block150_valid)) (branch 5677 (leaf 5673 block151 block151_valid) (leaf 5677 block152 block152_valid)))) (branch 5702 (branch 5694 (branch 5687 (leaf 5680 block153 block153_valid) (leaf 5687 block154 block154_valid)) (branch 5699 (leaf 5694 block155 block155_valid) (leaf 5699 block156 block156_valid))) (branch 5714 (branch 5706 (leaf 5702 block157 block157_valid) (leaf 5706 block158 block158_valid)) (branch 5719 (leaf 5714 block159 block159_valid) (leaf 5719 block160 block160_valid)))))

private def part161_175 : Reader :=
  (branch 5752 (branch 5739 (branch 5725 (leaf 5722 block161 block161_valid) (branch 5731 (leaf 5725 block162 block162_valid) (leaf 5731 block163 block163_valid))) (branch 5745 (branch 5742 (leaf 5739 block164 block164_valid) (leaf 5742 block165 block165_valid)) (branch 5748 (leaf 5745 block166 block166_valid) (leaf 5748 block167 block167_valid)))) (branch 5770 (branch 5764 (branch 5760 (leaf 5752 block168 block168_valid) (leaf 5760 block169 block169_valid)) (branch 5767 (leaf 5764 block170 block170_valid) (leaf 5767 block171 block171_valid))) (branch 5780 (branch 5773 (leaf 5770 block172 block172_valid) (leaf 5773 block173 block173_valid)) (branch 5785 (leaf 5780 block174 block174_valid) (leaf 5785 block175 block175_valid)))))

private def part146_175 : Reader :=
  (branch 5722 part146_160 part161_175)

private def part117_175 : Reader :=
  (branch 5644 part117_145 part146_175)

private def part176_189 : Reader :=
  (branch 5814 (branch 5797 (branch 5791 (leaf 5789 block176 block176_valid) (branch 5794 (leaf 5791 block177 block177_valid) (leaf 5794 block178 block178_valid))) (branch 5808 (branch 5803 (leaf 5797 block179 block179_valid) (leaf 5803 block180 block180_valid)) (branch 5812 (leaf 5808 block181 block181_valid) (leaf 5812 block182 block182_valid)))) (branch 5826 (branch 5817 (leaf 5814 block183 block183_valid) (branch 5820 (leaf 5817 block184 block184_valid) (leaf 5820 block185 block185_valid))) (branch 5835 (branch 5831 (leaf 5826 block186 block186_valid) (leaf 5831 block187 block187_valid)) (branch 5837 (leaf 5835 block188 block188_valid) (leaf 5837 block189 block189_valid)))))

private def part190_204 : Reader :=
  (branch 5863 (branch 5853 (branch 5843 (leaf 5840 block190 block190_valid) (branch 5847 (leaf 5843 block191 block191_valid) (leaf 5847 block192 block192_valid))) (branch 5859 (branch 5857 (leaf 5853 block193 block193_valid) (leaf 5857 block194 block194_valid)) (branch 5861 (leaf 5859 block195 block195_valid) (leaf 5861 block196 block196_valid)))) (branch 5878 (branch 5870 (branch 5865 (leaf 5863 block197 block197_valid) (leaf 5865 block198 block198_valid)) (branch 5874 (leaf 5870 block199 block199_valid) (leaf 5874 block200 block200_valid))) (branch 5882 (branch 5880 (leaf 5878 block201 block201_valid) (leaf 5880 block202 block202_valid)) (branch 5884 (leaf 5882 block203 block203_valid) (leaf 5884 block204 block204_valid)))))

private def part176_204 : Reader :=
  (branch 5840 part176_189 part190_204)

private def part205_219 : Reader :=
  (branch 5906 (branch 5898 (branch 5890 (leaf 5886 block205 block205_valid) (branch 5895 (leaf 5890 block206 block206_valid) (leaf 5895 block207 block207_valid))) (branch 5902 (branch 5900 (leaf 5898 block208 block208_valid) (leaf 5900 block209 block209_valid)) (branch 5904 (leaf 5902 block210 block210_valid) (leaf 5904 block211 block211_valid)))) (branch 5920 (branch 5913 (branch 5908 (leaf 5906 block212 block212_valid) (leaf 5908 block213 block213_valid)) (branch 5917 (leaf 5913 block214 block214_valid) (leaf 5917 block215 block215_valid))) (branch 5924 (branch 5922 (leaf 5920 block216 block216_valid) (leaf 5922 block217 block217_valid)) (branch 5926 (leaf 5924 block218 block218_valid) (leaf 5926 block219 block219_valid)))))

private def part220_234 : Reader :=
  (branch 5948 (branch 5939 (branch 5930 (leaf 5928 block220 block220_valid) (branch 5935 (leaf 5930 block221 block221_valid) (leaf 5935 block222 block222_valid))) (branch 5944 (branch 5942 (leaf 5939 block223 block223_valid) (leaf 5942 block224 block224_valid)) (branch 5946 (leaf 5944 block225 block225_valid) (leaf 5946 block226 block226_valid)))) (branch 5959 (branch 5952 (branch 5950 (leaf 5948 block227 block227_valid) (leaf 5950 block228 block228_valid)) (branch 5954 (leaf 5952 block229 block229_valid) (leaf 5954 block230 block230_valid))) (branch 5965 (branch 5962 (leaf 5959 block231 block231_valid) (leaf 5962 block232 block232_valid)) (branch 5967 (leaf 5965 block233 block233_valid) (leaf 5967 block234 block234_valid)))))

private def part205_234 : Reader :=
  (branch 5928 part205_219 part220_234)

private def part176_234 : Reader :=
  (branch 5886 part176_204 part205_234)

private def part117_234 : Reader :=
  (branch 5789 part117_175 part176_234)

private def part000_234 : Reader :=
  (branch 5378 part000_116 part117_234)

private def part235_248 : Reader :=
  (branch 5988 (branch 5975 (branch 5971 (leaf 5969 block235 block235_valid) (branch 5973 (leaf 5971 block236 block236_valid) (leaf 5973 block237 block237_valid))) (branch 5982 (branch 5977 (leaf 5975 block238 block238_valid) (leaf 5977 block239 block239_valid)) (branch 5985 (leaf 5982 block240 block240_valid) (leaf 5985 block241 block241_valid)))) (branch 5994 (branch 5990 (leaf 5988 block242 block242_valid) (branch 5992 (leaf 5990 block243 block243_valid) (leaf 5992 block244 block244_valid))) (branch 5998 (branch 5996 (leaf 5994 block245 block245_valid) (leaf 5996 block246 block246_valid)) (branch 6000 (leaf 5998 block247 block247_valid) (leaf 6000 block248 block248_valid)))))

private def part249_263 : Reader :=
  (branch 6021 (branch 6013 (branch 6007 (leaf 6004 block249 block249_valid) (branch 6011 (leaf 6007 block250 block250_valid) (leaf 6011 block251 block251_valid))) (branch 6017 (branch 6015 (leaf 6013 block252 block252_valid) (leaf 6015 block253 block253_valid)) (branch 6019 (leaf 6017 block254 block254_valid) (leaf 6019 block255 block255_valid)))) (branch 6032 (branch 6025 (branch 6023 (leaf 6021 block256 block256_valid) (leaf 6023 block257 block257_valid)) (branch 6027 (leaf 6025 block258 block258_valid) (leaf 6027 block259 block259_valid))) (branch 6037 (branch 6034 (leaf 6032 block260 block260_valid) (leaf 6034 block261 block261_valid)) (branch 6039 (leaf 6037 block262 block262_valid) (leaf 6039 block263 block263_valid)))))

private def part235_263 : Reader :=
  (branch 6004 part235_248 part249_263)

private def part264_278 : Reader :=
  (branch 6058 (branch 6047 (branch 6043 (leaf 6041 block264 block264_valid) (branch 6045 (leaf 6043 block265 block265_valid) (leaf 6045 block266 block266_valid))) (branch 6051 (branch 6049 (leaf 6047 block267 block267_valid) (leaf 6049 block268 block268_valid)) (branch 6055 (leaf 6051 block269 block269_valid) (leaf 6055 block270 block270_valid)))) (branch 6067 (branch 6063 (branch 6061 (leaf 6058 block271 block271_valid) (leaf 6061 block272 block272_valid)) (branch 6065 (leaf 6063 block273 block273_valid) (leaf 6065 block274 block274_valid))) (branch 6071 (branch 6069 (leaf 6067 block275 block275_valid) (leaf 6069 block276 block276_valid)) (branch 6073 (leaf 6071 block277 block277_valid) (leaf 6073 block278 block278_valid)))))

private def part279_293 : Reader :=
  (branch 6093 (branch 6084 (branch 6077 (leaf 6075 block279 block279_valid) (branch 6079 (leaf 6077 block280 block280_valid) (leaf 6079 block281 block281_valid))) (branch 6089 (branch 6086 (leaf 6084 block282 block282_valid) (leaf 6086 block283 block283_valid)) (branch 6091 (leaf 6089 block284 block284_valid) (leaf 6091 block285 block285_valid)))) (branch 6101 (branch 6097 (branch 6095 (leaf 6093 block286 block286_valid) (leaf 6095 block287 block287_valid)) (branch 6099 (leaf 6097 block288 block288_valid) (leaf 6099 block289 block289_valid))) (branch 6105 (branch 6103 (leaf 6101 block290 block290_valid) (leaf 6103 block291 block291_valid)) (branch 6107 (leaf 6105 block292 block292_valid) (leaf 6107 block293 block293_valid)))))

private def part264_293 : Reader :=
  (branch 6075 part264_278 part279_293)

private def part235_293 : Reader :=
  (branch 6041 part235_263 part264_293)

private def part294_307 : Reader :=
  (branch 6127 (branch 6119 (branch 6114 (leaf 6111 block294 block294_valid) (branch 6117 (leaf 6114 block295 block295_valid) (leaf 6117 block296 block296_valid))) (branch 6123 (branch 6121 (leaf 6119 block297 block297_valid) (leaf 6121 block298 block298_valid)) (branch 6125 (leaf 6123 block299 block299_valid) (leaf 6125 block300 block300_valid)))) (branch 6133 (branch 6129 (leaf 6127 block301 block301_valid) (branch 6131 (leaf 6129 block302 block302_valid) (leaf 6131 block303 block303_valid))) (branch 6137 (branch 6135 (leaf 6133 block304 block304_valid) (leaf 6135 block305 block305_valid)) (branch 6141 (leaf 6137 block306 block306_valid) (leaf 6141 block307 block307_valid)))))

private def part308_322 : Reader :=
  (branch 6158 (branch 6150 (branch 6146 (leaf 6143 block308 block308_valid) (branch 6148 (leaf 6146 block309 block309_valid) (leaf 6148 block310 block310_valid))) (branch 6154 (branch 6152 (leaf 6150 block311 block311_valid) (leaf 6152 block312 block312_valid)) (branch 6156 (leaf 6154 block313 block313_valid) (leaf 6156 block314 block314_valid)))) (branch 6166 (branch 6162 (branch 6160 (leaf 6158 block315 block315_valid) (leaf 6160 block316 block316_valid)) (branch 6164 (leaf 6162 block317 block317_valid) (leaf 6164 block318 block318_valid))) (branch 6172 (branch 6169 (leaf 6166 block319 block319_valid) (leaf 6169 block320 block320_valid)) (branch 6175 (leaf 6172 block321 block321_valid) (leaf 6175 block322 block322_valid)))))

private def part294_322 : Reader :=
  (branch 6143 part294_307 part308_322)

private def part323_337 : Reader :=
  (branch 6191 (branch 6183 (branch 6179 (leaf 6177 block323 block323_valid) (branch 6181 (leaf 6179 block324 block324_valid) (leaf 6181 block325 block325_valid))) (branch 6187 (branch 6185 (leaf 6183 block326 block326_valid) (leaf 6185 block327 block327_valid)) (branch 6189 (leaf 6187 block328 block328_valid) (leaf 6189 block329 block329_valid)))) (branch 6199 (branch 6195 (branch 6193 (leaf 6191 block330 block330_valid) (leaf 6193 block331 block331_valid)) (branch 6197 (leaf 6195 block332 block332_valid) (leaf 6197 block333 block333_valid))) (branch 6205 (branch 6203 (leaf 6199 block334 block334_valid) (leaf 6203 block335 block335_valid)) (branch 6208 (leaf 6205 block336 block336_valid) (leaf 6208 block337 block337_valid)))))

private def part338_352 : Reader :=
  (branch 6224 (branch 6216 (branch 6212 (leaf 6210 block338 block338_valid) (branch 6214 (leaf 6212 block339 block339_valid) (leaf 6214 block340 block340_valid))) (branch 6220 (branch 6218 (leaf 6216 block341 block341_valid) (leaf 6218 block342 block342_valid)) (branch 6222 (leaf 6220 block343 block343_valid) (leaf 6222 block344 block344_valid)))) (branch 6232 (branch 6228 (branch 6226 (leaf 6224 block345 block345_valid) (leaf 6226 block346 block346_valid)) (branch 6230 (leaf 6228 block347 block347_valid) (leaf 6230 block348 block348_valid))) (branch 6238 (branch 6235 (leaf 6232 block349 block349_valid) (leaf 6235 block350 block350_valid)) (branch 6241 (leaf 6238 block351 block351_valid) (leaf 6241 block352 block352_valid)))))

private def part323_352 : Reader :=
  (branch 6210 part323_337 part338_352)

private def part294_352 : Reader :=
  (branch 6177 part294_322 part323_352)

private def part235_352 : Reader :=
  (branch 6111 part235_293 part294_352)

private def part353_366 : Reader :=
  (branch 6257 (branch 6249 (branch 6245 (leaf 6243 block353 block353_valid) (branch 6247 (leaf 6245 block354 block354_valid) (leaf 6247 block355 block355_valid))) (branch 6253 (branch 6251 (leaf 6249 block356 block356_valid) (leaf 6251 block357 block357_valid)) (branch 6255 (leaf 6253 block358 block358_valid) (leaf 6255 block359 block359_valid)))) (branch 6263 (branch 6259 (leaf 6257 block360 block360_valid) (branch 6261 (leaf 6259 block361 block361_valid) (leaf 6261 block362 block362_valid))) (branch 6267 (branch 6265 (leaf 6263 block363 block363_valid) (leaf 6265 block364 block364_valid)) (branch 6270 (leaf 6267 block365 block365_valid) (leaf 6270 block366 block366_valid)))))

private def part367_381 : Reader :=
  (branch 6288 (branch 6280 (branch 6276 (leaf 6273 block367 block367_valid) (branch 6278 (leaf 6276 block368 block368_valid) (leaf 6278 block369 block369_valid))) (branch 6284 (branch 6282 (leaf 6280 block370 block370_valid) (leaf 6282 block371 block371_valid)) (branch 6286 (leaf 6284 block372 block372_valid) (leaf 6286 block373 block373_valid)))) (branch 6296 (branch 6292 (branch 6290 (leaf 6288 block374 block374_valid) (leaf 6290 block375 block375_valid)) (branch 6294 (leaf 6292 block376 block376_valid) (leaf 6294 block377 block377_valid))) (branch 6300 (branch 6298 (leaf 6296 block378 block378_valid) (leaf 6298 block379 block379_valid)) (branch 6302 (leaf 6300 block380 block380_valid) (leaf 6302 block381 block381_valid)))))

private def part353_381 : Reader :=
  (branch 6273 part353_366 part367_381)

private def part382_396 : Reader :=
  (branch 6320 (branch 6312 (branch 6306 (leaf 6304 block382 block382_valid) (branch 6309 (leaf 6306 block383 block383_valid) (leaf 6309 block384 block384_valid))) (branch 6316 (branch 6314 (leaf 6312 block385 block385_valid) (leaf 6314 block386 block386_valid)) (branch 6318 (leaf 6316 block387 block387_valid) (leaf 6318 block388 block388_valid)))) (branch 6328 (branch 6324 (branch 6322 (leaf 6320 block389 block389_valid) (leaf 6322 block390 block390_valid)) (branch 6326 (leaf 6324 block391 block391_valid) (leaf 6326 block392 block392_valid))) (branch 6332 (branch 6330 (leaf 6328 block393 block393_valid) (leaf 6330 block394 block394_valid)) (branch 6334 (leaf 6332 block395 block395_valid) (leaf 6334 block396 block396_valid)))))

private def part397_411 : Reader :=
  (branch 6352 (branch 6342 (branch 6338 (leaf 6336 block397 block397_valid) (branch 6340 (leaf 6338 block398 block398_valid) (leaf 6340 block399 block399_valid))) (branch 6347 (branch 6344 (leaf 6342 block400 block400_valid) (leaf 6344 block401 block401_valid)) (branch 6350 (leaf 6347 block402 block402_valid) (leaf 6350 block403 block403_valid)))) (branch 6360 (branch 6356 (branch 6354 (leaf 6352 block404 block404_valid) (leaf 6354 block405 block405_valid)) (branch 6358 (leaf 6356 block406 block406_valid) (leaf 6358 block407 block407_valid))) (branch 6364 (branch 6362 (leaf 6360 block408 block408_valid) (leaf 6362 block409 block409_valid)) (branch 6366 (leaf 6364 block410 block410_valid) (leaf 6366 block411 block411_valid)))))

private def part382_411 : Reader :=
  (branch 6336 part382_396 part397_411)

private def part353_411 : Reader :=
  (branch 6304 part353_381 part382_411)

private def part412_425 : Reader :=
  (branch 6382 (branch 6374 (branch 6370 (leaf 6368 block412 block412_valid) (branch 6372 (leaf 6370 block413 block413_valid) (leaf 6372 block414 block414_valid))) (branch 6378 (branch 6376 (leaf 6374 block415 block415_valid) (leaf 6376 block416 block416_valid)) (branch 6380 (leaf 6378 block417 block417_valid) (leaf 6380 block418 block418_valid)))) (branch 6389 (branch 6384 (leaf 6382 block419 block419_valid) (branch 6387 (leaf 6384 block420 block420_valid) (leaf 6387 block421 block421_valid))) (branch 6394 (branch 6392 (leaf 6389 block422 block422_valid) (leaf 6392 block423 block423_valid)) (branch 6396 (leaf 6394 block424 block424_valid) (leaf 6396 block425 block425_valid)))))

private def part426_440 : Reader :=
  (branch 6412 (branch 6404 (branch 6400 (leaf 6398 block426 block426_valid) (branch 6402 (leaf 6400 block427 block427_valid) (leaf 6402 block428 block428_valid))) (branch 6408 (branch 6406 (leaf 6404 block429 block429_valid) (leaf 6406 block430 block430_valid)) (branch 6410 (leaf 6408 block431 block431_valid) (leaf 6410 block432 block432_valid)))) (branch 6420 (branch 6416 (branch 6414 (leaf 6412 block433 block433_valid) (leaf 6414 block434 block434_valid)) (branch 6418 (leaf 6416 block435 block435_valid) (leaf 6418 block436 block436_valid))) (branch 6424 (branch 6422 (leaf 6420 block437 block437_valid) (leaf 6422 block438 block438_valid)) (branch 6426 (leaf 6424 block439 block439_valid) (leaf 6426 block440 block440_valid)))))

private def part412_440 : Reader :=
  (branch 6398 part412_425 part426_440)

private def part441_455 : Reader :=
  (branch 6444 (branch 6436 (branch 6431 (leaf 6428 block441 block441_valid) (branch 6434 (leaf 6431 block442 block442_valid) (leaf 6434 block443 block443_valid))) (branch 6440 (branch 6438 (leaf 6436 block444 block444_valid) (leaf 6438 block445 block445_valid)) (branch 6442 (leaf 6440 block446 block446_valid) (leaf 6442 block447 block447_valid)))) (branch 6452 (branch 6448 (branch 6446 (leaf 6444 block448 block448_valid) (leaf 6446 block449 block449_valid)) (branch 6450 (leaf 6448 block450 block450_valid) (leaf 6450 block451 block451_valid))) (branch 6456 (branch 6454 (leaf 6452 block452 block452_valid) (leaf 6454 block453 block453_valid)) (branch 6458 (leaf 6456 block454 block454_valid) (leaf 6458 block455 block455_valid)))))

private def part456_470 : Reader :=
  (branch 6475 (branch 6466 (branch 6462 (leaf 6460 block456 block456_valid) (branch 6464 (leaf 6462 block457 block457_valid) (leaf 6464 block458 block458_valid))) (branch 6470 (branch 6468 (leaf 6466 block459 block459_valid) (leaf 6468 block460 block460_valid)) (branch 6472 (leaf 6470 block461 block461_valid) (leaf 6472 block462 block462_valid)))) (branch 6484 (branch 6480 (branch 6477 (leaf 6475 block463 block463_valid) (leaf 6477 block464 block464_valid)) (branch 6482 (leaf 6480 block465 block465_valid) (leaf 6482 block466 block466_valid))) (branch 6488 (branch 6486 (leaf 6484 block467 block467_valid) (leaf 6486 block468 block468_valid)) (branch 6490 (leaf 6488 block469 block469_valid) (leaf 6490 block470 block470_valid)))))

private def part441_470 : Reader :=
  (branch 6460 part441_455 part456_470)

private def part412_470 : Reader :=
  (branch 6428 part412_440 part441_470)

private def part353_470 : Reader :=
  (branch 6368 part353_411 part412_470)

private def part235_470 : Reader :=
  (branch 6243 part235_352 part353_470)

private def part000_470 : Reader :=
  (branch 5969 part000_234 part235_470)

private def part471_484 : Reader :=
  (branch 6506 (branch 6498 (branch 6494 (leaf 6492 block471 block471_valid) (branch 6496 (leaf 6494 block472 block472_valid) (leaf 6496 block473 block473_valid))) (branch 6502 (branch 6500 (leaf 6498 block474 block474_valid) (leaf 6500 block475 block475_valid)) (branch 6504 (leaf 6502 block476 block476_valid) (leaf 6504 block477 block477_valid)))) (branch 6512 (branch 6508 (leaf 6506 block478 block478_valid) (branch 6510 (leaf 6508 block479 block479_valid) (leaf 6510 block480 block480_valid))) (branch 6516 (branch 6514 (leaf 6512 block481 block481_valid) (leaf 6514 block482 block482_valid)) (branch 6518 (leaf 6516 block483 block483_valid) (leaf 6518 block484 block484_valid)))))

private def part485_499 : Reader :=
  (branch 6536 (branch 6528 (branch 6523 (leaf 6520 block485 block485_valid) (branch 6526 (leaf 6523 block486 block486_valid) (leaf 6526 block487 block487_valid))) (branch 6532 (branch 6530 (leaf 6528 block488 block488_valid) (leaf 6530 block489 block489_valid)) (branch 6534 (leaf 6532 block490 block490_valid) (leaf 6534 block491 block491_valid)))) (branch 6544 (branch 6540 (branch 6538 (leaf 6536 block492 block492_valid) (leaf 6538 block493 block493_valid)) (branch 6542 (leaf 6540 block494 block494_valid) (leaf 6542 block495 block495_valid))) (branch 6548 (branch 6546 (leaf 6544 block496 block496_valid) (leaf 6546 block497 block497_valid)) (branch 6550 (leaf 6548 block498 block498_valid) (leaf 6550 block499 block499_valid)))))

private def part471_499 : Reader :=
  (branch 6520 part471_484 part485_499)

private def part500_514 : Reader :=
  (branch 6566 (branch 6558 (branch 6554 (leaf 6552 block500 block500_valid) (branch 6556 (leaf 6554 block501 block501_valid) (leaf 6556 block502 block502_valid))) (branch 6562 (branch 6560 (leaf 6558 block503 block503_valid) (leaf 6560 block504 block504_valid)) (branch 6564 (leaf 6562 block505 block505_valid) (leaf 6564 block506 block506_valid)))) (branch 6575 (branch 6570 (branch 6568 (leaf 6566 block507 block507_valid) (leaf 6568 block508 block508_valid)) (branch 6573 (leaf 6570 block509 block509_valid) (leaf 6573 block510 block510_valid))) (branch 6580 (branch 6578 (leaf 6575 block511 block511_valid) (leaf 6578 block512 block512_valid)) (branch 6582 (leaf 6580 block513 block513_valid) (leaf 6582 block514 block514_valid)))))

private def part515_529 : Reader :=
  (branch 6598 (branch 6590 (branch 6586 (leaf 6584 block515 block515_valid) (branch 6588 (leaf 6586 block516 block516_valid) (leaf 6588 block517 block517_valid))) (branch 6594 (branch 6592 (leaf 6590 block518 block518_valid) (leaf 6592 block519 block519_valid)) (branch 6596 (leaf 6594 block520 block520_valid) (leaf 6596 block521 block521_valid)))) (branch 6606 (branch 6602 (branch 6600 (leaf 6598 block522 block522_valid) (leaf 6600 block523 block523_valid)) (branch 6604 (leaf 6602 block524 block524_valid) (leaf 6604 block525 block525_valid))) (branch 6610 (branch 6608 (leaf 6606 block526 block526_valid) (leaf 6608 block527 block527_valid)) (branch 6612 (leaf 6610 block528 block528_valid) (leaf 6612 block529 block529_valid)))))

private def part500_529 : Reader :=
  (branch 6584 part500_514 part515_529)

private def part471_529 : Reader :=
  (branch 6552 part471_499 part500_529)

private def part530_543 : Reader :=
  (branch 6629 (branch 6620 (branch 6616 (leaf 6614 block530 block530_valid) (branch 6618 (leaf 6616 block531 block531_valid) (leaf 6618 block532 block532_valid))) (branch 6624 (branch 6622 (leaf 6620 block533 block533_valid) (leaf 6622 block534 block534_valid)) (branch 6626 (leaf 6624 block535 block535_valid) (leaf 6626 block536 block536_valid)))) (branch 6635 (branch 6631 (leaf 6629 block537 block537_valid) (branch 6633 (leaf 6631 block538 block538_valid) (leaf 6633 block539 block539_valid))) (branch 6639 (branch 6637 (leaf 6635 block540 block540_valid) (leaf 6637 block541 block541_valid)) (branch 6641 (leaf 6639 block542 block542_valid) (leaf 6641 block543 block543_valid)))))

private def part544_558 : Reader :=
  (branch 6657 (branch 6649 (branch 6645 (leaf 6643 block544 block544_valid) (branch 6647 (leaf 6645 block545 block545_valid) (leaf 6647 block546 block546_valid))) (branch 6653 (branch 6651 (leaf 6649 block547 block547_valid) (leaf 6651 block548 block548_valid)) (branch 6655 (leaf 6653 block549 block549_valid) (leaf 6655 block550 block550_valid)))) (branch 6665 (branch 6661 (branch 6659 (leaf 6657 block551 block551_valid) (leaf 6659 block552 block552_valid)) (branch 6663 (leaf 6661 block553 block553_valid) (leaf 6663 block554 block554_valid))) (branch 6669 (branch 6667 (leaf 6665 block555 block555_valid) (leaf 6667 block556 block556_valid)) (branch 6671 (leaf 6669 block557 block557_valid) (leaf 6671 block558 block558_valid)))))

private def part530_558 : Reader :=
  (branch 6643 part530_543 part544_558)

private def part559_573 : Reader :=
  (branch 6688 (branch 6679 (branch 6675 (leaf 6673 block559 block559_valid) (branch 6677 (leaf 6675 block560 block560_valid) (leaf 6677 block561 block561_valid))) (branch 6684 (branch 6681 (leaf 6679 block562 block562_valid) (leaf 6681 block563 block563_valid)) (branch 6686 (leaf 6684 block564 block564_valid) (leaf 6686 block565 block565_valid)))) (branch 6696 (branch 6692 (branch 6690 (leaf 6688 block566 block566_valid) (leaf 6690 block567 block567_valid)) (branch 6694 (leaf 6692 block568 block568_valid) (leaf 6694 block569 block569_valid))) (branch 6700 (branch 6698 (leaf 6696 block570 block570_valid) (leaf 6698 block571 block571_valid)) (branch 6702 (leaf 6700 block572 block572_valid) (leaf 6702 block573 block573_valid)))))

private def part574_588 : Reader :=
  (branch 6718 (branch 6710 (branch 6706 (leaf 6704 block574 block574_valid) (branch 6708 (leaf 6706 block575 block575_valid) (leaf 6708 block576 block576_valid))) (branch 6714 (branch 6712 (leaf 6710 block577 block577_valid) (leaf 6712 block578 block578_valid)) (branch 6716 (leaf 6714 block579 block579_valid) (leaf 6716 block580 block580_valid)))) (branch 6726 (branch 6722 (branch 6720 (leaf 6718 block581 block581_valid) (leaf 6720 block582 block582_valid)) (branch 6724 (leaf 6722 block583 block583_valid) (leaf 6724 block584 block584_valid))) (branch 6730 (branch 6728 (leaf 6726 block585 block585_valid) (leaf 6728 block586 block586_valid)) (branch 6732 (leaf 6730 block587 block587_valid) (leaf 6732 block588 block588_valid)))))

private def part559_588 : Reader :=
  (branch 6704 part559_573 part574_588)

private def part530_588 : Reader :=
  (branch 6673 part530_558 part559_588)

private def part471_588 : Reader :=
  (branch 6614 part471_529 part530_588)

private def part589_602 : Reader :=
  (branch 6749 (branch 6740 (branch 6736 (leaf 6734 block589 block589_valid) (branch 6738 (leaf 6736 block590 block590_valid) (leaf 6738 block591 block591_valid))) (branch 6745 (branch 6743 (leaf 6740 block592 block592_valid) (leaf 6743 block593 block593_valid)) (branch 6747 (leaf 6745 block594 block594_valid) (leaf 6747 block595 block595_valid)))) (branch 6755 (branch 6751 (leaf 6749 block596 block596_valid) (branch 6753 (leaf 6751 block597 block597_valid) (leaf 6753 block598 block598_valid))) (branch 6759 (branch 6757 (leaf 6755 block599 block599_valid) (leaf 6757 block600 block600_valid)) (branch 6761 (leaf 6759 block601 block601_valid) (leaf 6761 block602 block602_valid)))))

private def part603_617 : Reader :=
  (branch 6777 (branch 6769 (branch 6765 (leaf 6763 block603 block603_valid) (branch 6767 (leaf 6765 block604 block604_valid) (leaf 6767 block605 block605_valid))) (branch 6773 (branch 6771 (leaf 6769 block606 block606_valid) (leaf 6771 block607 block607_valid)) (branch 6775 (leaf 6773 block608 block608_valid) (leaf 6775 block609 block609_valid)))) (branch 6785 (branch 6781 (branch 6779 (leaf 6777 block610 block610_valid) (leaf 6779 block611 block611_valid)) (branch 6783 (leaf 6781 block612 block612_valid) (leaf 6783 block613 block613_valid))) (branch 6789 (branch 6787 (leaf 6785 block614 block614_valid) (leaf 6787 block615 block615_valid)) (branch 6791 (leaf 6789 block616 block616_valid) (leaf 6791 block617 block617_valid)))))

private def part589_617 : Reader :=
  (branch 6763 part589_602 part603_617)

private def part618_632 : Reader :=
  (branch 6808 (branch 6799 (branch 6795 (leaf 6793 block618 block618_valid) (branch 6797 (leaf 6795 block619 block619_valid) (leaf 6797 block620 block620_valid))) (branch 6803 (branch 6801 (leaf 6799 block621 block621_valid) (leaf 6801 block622 block622_valid)) (branch 6806 (leaf 6803 block623 block623_valid) (leaf 6806 block624 block624_valid)))) (branch 6816 (branch 6812 (branch 6810 (leaf 6808 block625 block625_valid) (leaf 6810 block626 block626_valid)) (branch 6814 (leaf 6812 block627 block627_valid) (leaf 6814 block628 block628_valid))) (branch 6820 (branch 6818 (leaf 6816 block629 block629_valid) (leaf 6818 block630 block630_valid)) (branch 6822 (leaf 6820 block631 block631_valid) (leaf 6822 block632 block632_valid)))))

private def part633_647 : Reader :=
  (branch 6838 (branch 6830 (branch 6826 (leaf 6824 block633 block633_valid) (branch 6828 (leaf 6826 block634 block634_valid) (leaf 6828 block635 block635_valid))) (branch 6834 (branch 6832 (leaf 6830 block636 block636_valid) (leaf 6832 block637 block637_valid)) (branch 6836 (leaf 6834 block638 block638_valid) (leaf 6836 block639 block639_valid)))) (branch 6846 (branch 6842 (branch 6840 (leaf 6838 block640 block640_valid) (leaf 6840 block641 block641_valid)) (branch 6844 (leaf 6842 block642 block642_valid) (leaf 6844 block643 block643_valid))) (branch 6850 (branch 6848 (leaf 6846 block644 block644_valid) (leaf 6848 block645 block645_valid)) (branch 6852 (leaf 6850 block646 block646_valid) (leaf 6852 block647 block647_valid)))))

private def part618_647 : Reader :=
  (branch 6824 part618_632 part633_647)

private def part589_647 : Reader :=
  (branch 6793 part589_617 part618_647)

private def part648_661 : Reader :=
  (branch 6868 (branch 6860 (branch 6856 (leaf 6854 block648 block648_valid) (branch 6858 (leaf 6856 block649 block649_valid) (leaf 6858 block650 block650_valid))) (branch 6864 (branch 6862 (leaf 6860 block651 block651_valid) (leaf 6862 block652 block652_valid)) (branch 6866 (leaf 6864 block653 block653_valid) (leaf 6866 block654 block654_valid)))) (branch 6875 (branch 6871 (leaf 6868 block655 block655_valid) (branch 6873 (leaf 6871 block656 block656_valid) (leaf 6873 block657 block657_valid))) (branch 6879 (branch 6877 (leaf 6875 block658 block658_valid) (leaf 6877 block659 block659_valid)) (branch 6881 (leaf 6879 block660 block660_valid) (leaf 6881 block661 block661_valid)))))

private def part662_676 : Reader :=
  (branch 6897 (branch 6889 (branch 6885 (leaf 6883 block662 block662_valid) (branch 6887 (leaf 6885 block663 block663_valid) (leaf 6887 block664 block664_valid))) (branch 6893 (branch 6891 (leaf 6889 block665 block665_valid) (leaf 6891 block666 block666_valid)) (branch 6895 (leaf 6893 block667 block667_valid) (leaf 6895 block668 block668_valid)))) (branch 6905 (branch 6901 (branch 6899 (leaf 6897 block669 block669_valid) (leaf 6899 block670 block670_valid)) (branch 6903 (leaf 6901 block671 block671_valid) (leaf 6903 block672 block672_valid))) (branch 6909 (branch 6907 (leaf 6905 block673 block673_valid) (leaf 6907 block674 block674_valid)) (branch 6911 (leaf 6909 block675 block675_valid) (leaf 6911 block676 block676_valid)))))

private def part648_676 : Reader :=
  (branch 6883 part648_661 part662_676)

private def part677_691 : Reader :=
  (branch 6927 (branch 6919 (branch 6915 (leaf 6913 block677 block677_valid) (branch 6917 (leaf 6915 block678 block678_valid) (leaf 6917 block679 block679_valid))) (branch 6923 (branch 6921 (leaf 6919 block680 block680_valid) (leaf 6921 block681 block681_valid)) (branch 6925 (leaf 6923 block682 block682_valid) (leaf 6925 block683 block683_valid)))) (branch 6935 (branch 6931 (branch 6929 (leaf 6927 block684 block684_valid) (leaf 6929 block685 block685_valid)) (branch 6933 (leaf 6931 block686 block686_valid) (leaf 6933 block687 block687_valid))) (branch 6940 (branch 6937 (leaf 6935 block688 block688_valid) (leaf 6937 block689 block689_valid)) (branch 6942 (leaf 6940 block690 block690_valid) (leaf 6942 block691 block691_valid)))))

private def part692_706 : Reader :=
  (branch 6958 (branch 6950 (branch 6946 (leaf 6944 block692 block692_valid) (branch 6948 (leaf 6946 block693 block693_valid) (leaf 6948 block694 block694_valid))) (branch 6954 (branch 6952 (leaf 6950 block695 block695_valid) (leaf 6952 block696 block696_valid)) (branch 6956 (leaf 6954 block697 block697_valid) (leaf 6956 block698 block698_valid)))) (branch 6966 (branch 6962 (branch 6960 (leaf 6958 block699 block699_valid) (leaf 6960 block700 block700_valid)) (branch 6964 (leaf 6962 block701 block701_valid) (leaf 6964 block702 block702_valid))) (branch 6970 (branch 6968 (leaf 6966 block703 block703_valid) (leaf 6968 block704 block704_valid)) (branch 6972 (leaf 6970 block705 block705_valid) (leaf 6972 block706 block706_valid)))))

private def part677_706 : Reader :=
  (branch 6944 part677_691 part692_706)

private def part648_706 : Reader :=
  (branch 6913 part648_676 part677_706)

private def part589_706 : Reader :=
  (branch 6854 part589_647 part648_706)

private def part471_706 : Reader :=
  (branch 6734 part471_588 part589_706)

private def part707_720 : Reader :=
  (branch 6988 (branch 6980 (branch 6976 (leaf 6974 block707 block707_valid) (branch 6978 (leaf 6976 block708 block708_valid) (leaf 6978 block709 block709_valid))) (branch 6984 (branch 6982 (leaf 6980 block710 block710_valid) (leaf 6982 block711 block711_valid)) (branch 6986 (leaf 6984 block712 block712_valid) (leaf 6986 block713 block713_valid)))) (branch 6994 (branch 6990 (leaf 6988 block714 block714_valid) (branch 6992 (leaf 6990 block715 block715_valid) (leaf 6992 block716 block716_valid))) (branch 6998 (branch 6996 (leaf 6994 block717 block717_valid) (leaf 6996 block718 block718_valid)) (branch 7000 (leaf 6998 block719 block719_valid) (leaf 7000 block720 block720_valid)))))

private def part721_735 : Reader :=
  (branch 7017 (branch 7008 (branch 7004 (leaf 7002 block721 block721_valid) (branch 7006 (leaf 7004 block722 block722_valid) (leaf 7006 block723 block723_valid))) (branch 7013 (branch 7010 (leaf 7008 block724 block724_valid) (leaf 7010 block725 block725_valid)) (branch 7015 (leaf 7013 block726 block726_valid) (leaf 7015 block727 block727_valid)))) (branch 7025 (branch 7021 (branch 7019 (leaf 7017 block728 block728_valid) (leaf 7019 block729 block729_valid)) (branch 7023 (leaf 7021 block730 block730_valid) (leaf 7023 block731 block731_valid))) (branch 7029 (branch 7027 (leaf 7025 block732 block732_valid) (leaf 7027 block733 block733_valid)) (branch 7031 (leaf 7029 block734 block734_valid) (leaf 7031 block735 block735_valid)))))

private def part707_735 : Reader :=
  (branch 7002 part707_720 part721_735)

private def part736_750 : Reader :=
  (branch 7047 (branch 7039 (branch 7035 (leaf 7033 block736 block736_valid) (branch 7037 (leaf 7035 block737 block737_valid) (leaf 7037 block738 block738_valid))) (branch 7043 (branch 7041 (leaf 7039 block739 block739_valid) (leaf 7041 block740 block740_valid)) (branch 7045 (leaf 7043 block741 block741_valid) (leaf 7045 block742 block742_valid)))) (branch 7055 (branch 7051 (branch 7049 (leaf 7047 block743 block743_valid) (leaf 7049 block744 block744_valid)) (branch 7053 (leaf 7051 block745 block745_valid) (leaf 7053 block746 block746_valid))) (branch 7059 (branch 7057 (leaf 7055 block747 block747_valid) (leaf 7057 block748 block748_valid)) (branch 7061 (leaf 7059 block749 block749_valid) (leaf 7061 block750 block750_valid)))))

private def part751_765 : Reader :=
  (branch 7077 (branch 7069 (branch 7065 (leaf 7063 block751 block751_valid) (branch 7067 (leaf 7065 block752 block752_valid) (leaf 7067 block753 block753_valid))) (branch 7073 (branch 7071 (leaf 7069 block754 block754_valid) (leaf 7071 block755 block755_valid)) (branch 7075 (leaf 7073 block756 block756_valid) (leaf 7075 block757 block757_valid)))) (branch 7085 (branch 7081 (branch 7079 (leaf 7077 block758 block758_valid) (leaf 7079 block759 block759_valid)) (branch 7083 (leaf 7081 block760 block760_valid) (leaf 7083 block761 block761_valid))) (branch 7089 (branch 7087 (leaf 7085 block762 block762_valid) (leaf 7087 block763 block763_valid)) (branch 7092 (leaf 7089 block764 block764_valid) (leaf 7092 block765 block765_valid)))))

private def part736_765 : Reader :=
  (branch 7063 part736_750 part751_765)

private def part707_765 : Reader :=
  (branch 7033 part707_735 part736_765)

private def part766_779 : Reader :=
  (branch 7108 (branch 7100 (branch 7096 (leaf 7094 block766 block766_valid) (branch 7098 (leaf 7096 block767 block767_valid) (leaf 7098 block768 block768_valid))) (branch 7104 (branch 7102 (leaf 7100 block769 block769_valid) (leaf 7102 block770 block770_valid)) (branch 7106 (leaf 7104 block771 block771_valid) (leaf 7106 block772 block772_valid)))) (branch 7114 (branch 7110 (leaf 7108 block773 block773_valid) (branch 7112 (leaf 7110 block774 block774_valid) (leaf 7112 block775 block775_valid))) (branch 7118 (branch 7116 (leaf 7114 block776 block776_valid) (leaf 7116 block777 block777_valid)) (branch 7120 (leaf 7118 block778 block778_valid) (leaf 7120 block779 block779_valid)))))

private def part780_794 : Reader :=
  (branch 7136 (branch 7128 (branch 7124 (leaf 7122 block780 block780_valid) (branch 7126 (leaf 7124 block781 block781_valid) (leaf 7126 block782 block782_valid))) (branch 7132 (branch 7130 (leaf 7128 block783 block783_valid) (leaf 7130 block784 block784_valid)) (branch 7134 (leaf 7132 block785 block785_valid) (leaf 7134 block786 block786_valid)))) (branch 7144 (branch 7140 (branch 7138 (leaf 7136 block787 block787_valid) (leaf 7138 block788 block788_valid)) (branch 7142 (leaf 7140 block789 block789_valid) (leaf 7142 block790 block790_valid))) (branch 7148 (branch 7146 (leaf 7144 block791 block791_valid) (leaf 7146 block792 block792_valid)) (branch 7150 (leaf 7148 block793 block793_valid) (leaf 7150 block794 block794_valid)))))

private def part766_794 : Reader :=
  (branch 7122 part766_779 part780_794)

private def part795_809 : Reader :=
  (branch 7166 (branch 7158 (branch 7154 (leaf 7152 block795 block795_valid) (branch 7156 (leaf 7154 block796 block796_valid) (leaf 7156 block797 block797_valid))) (branch 7162 (branch 7160 (leaf 7158 block798 block798_valid) (leaf 7160 block799 block799_valid)) (branch 7164 (leaf 7162 block800 block800_valid) (leaf 7164 block801 block801_valid)))) (branch 7175 (branch 7170 (branch 7168 (leaf 7166 block802 block802_valid) (leaf 7168 block803 block803_valid)) (branch 7172 (leaf 7170 block804 block804_valid) (leaf 7172 block805 block805_valid))) (branch 7179 (branch 7177 (leaf 7175 block806 block806_valid) (leaf 7177 block807 block807_valid)) (branch 7181 (leaf 7179 block808 block808_valid) (leaf 7181 block809 block809_valid)))))

private def part810_824 : Reader :=
  (branch 7197 (branch 7189 (branch 7185 (leaf 7183 block810 block810_valid) (branch 7187 (leaf 7185 block811 block811_valid) (leaf 7187 block812 block812_valid))) (branch 7193 (branch 7191 (leaf 7189 block813 block813_valid) (leaf 7191 block814 block814_valid)) (branch 7195 (leaf 7193 block815 block815_valid) (leaf 7195 block816 block816_valid)))) (branch 7205 (branch 7201 (branch 7199 (leaf 7197 block817 block817_valid) (leaf 7199 block818 block818_valid)) (branch 7203 (leaf 7201 block819 block819_valid) (leaf 7203 block820 block820_valid))) (branch 7209 (branch 7207 (leaf 7205 block821 block821_valid) (leaf 7207 block822 block822_valid)) (branch 7211 (leaf 7209 block823 block823_valid) (leaf 7211 block824 block824_valid)))))

private def part795_824 : Reader :=
  (branch 7183 part795_809 part810_824)

private def part766_824 : Reader :=
  (branch 7152 part766_794 part795_824)

private def part707_824 : Reader :=
  (branch 7094 part707_765 part766_824)

private def part825_838 : Reader :=
  (branch 7227 (branch 7219 (branch 7215 (leaf 7213 block825 block825_valid) (branch 7217 (leaf 7215 block826 block826_valid) (leaf 7217 block827 block827_valid))) (branch 7223 (branch 7221 (leaf 7219 block828 block828_valid) (leaf 7221 block829 block829_valid)) (branch 7225 (leaf 7223 block830 block830_valid) (leaf 7225 block831 block831_valid)))) (branch 7233 (branch 7229 (leaf 7227 block832 block832_valid) (branch 7231 (leaf 7229 block833 block833_valid) (leaf 7231 block834 block834_valid))) (branch 7237 (branch 7235 (leaf 7233 block835 block835_valid) (leaf 7235 block836 block836_valid)) (branch 7239 (leaf 7237 block837 block837_valid) (leaf 7239 block838 block838_valid)))))

private def part839_853 : Reader :=
  (branch 7255 (branch 7247 (branch 7243 (leaf 7241 block839 block839_valid) (branch 7245 (leaf 7243 block840 block840_valid) (leaf 7245 block841 block841_valid))) (branch 7251 (branch 7249 (leaf 7247 block842 block842_valid) (leaf 7249 block843 block843_valid)) (branch 7253 (leaf 7251 block844 block844_valid) (leaf 7253 block845 block845_valid)))) (branch 7264 (branch 7259 (branch 7257 (leaf 7255 block846 block846_valid) (leaf 7257 block847 block847_valid)) (branch 7262 (leaf 7259 block848 block848_valid) (leaf 7262 block849 block849_valid))) (branch 7268 (branch 7266 (leaf 7264 block850 block850_valid) (leaf 7266 block851 block851_valid)) (branch 7270 (leaf 7268 block852 block852_valid) (leaf 7270 block853 block853_valid)))))

private def part825_853 : Reader :=
  (branch 7241 part825_838 part839_853)

private def part854_868 : Reader :=
  (branch 7286 (branch 7278 (branch 7274 (leaf 7272 block854 block854_valid) (branch 7276 (leaf 7274 block855 block855_valid) (leaf 7276 block856 block856_valid))) (branch 7282 (branch 7280 (leaf 7278 block857 block857_valid) (leaf 7280 block858 block858_valid)) (branch 7284 (leaf 7282 block859 block859_valid) (leaf 7284 block860 block860_valid)))) (branch 7294 (branch 7290 (branch 7288 (leaf 7286 block861 block861_valid) (leaf 7288 block862 block862_valid)) (branch 7292 (leaf 7290 block863 block863_valid) (leaf 7292 block864 block864_valid))) (branch 7298 (branch 7296 (leaf 7294 block865 block865_valid) (leaf 7296 block866 block866_valid)) (branch 7300 (leaf 7298 block867 block867_valid) (leaf 7300 block868 block868_valid)))))

private def part869_883 : Reader :=
  (branch 7316 (branch 7308 (branch 7304 (leaf 7302 block869 block869_valid) (branch 7306 (leaf 7304 block870 block870_valid) (leaf 7306 block871 block871_valid))) (branch 7312 (branch 7310 (leaf 7308 block872 block872_valid) (leaf 7310 block873 block873_valid)) (branch 7314 (leaf 7312 block874 block874_valid) (leaf 7314 block875 block875_valid)))) (branch 7324 (branch 7320 (branch 7318 (leaf 7316 block876 block876_valid) (leaf 7318 block877 block877_valid)) (branch 7322 (leaf 7320 block878 block878_valid) (leaf 7322 block879 block879_valid))) (branch 7328 (branch 7326 (leaf 7324 block880 block880_valid) (leaf 7326 block881 block881_valid)) (branch 7330 (leaf 7328 block882 block882_valid) (leaf 7330 block883 block883_valid)))))

private def part854_883 : Reader :=
  (branch 7302 part854_868 part869_883)

private def part825_883 : Reader :=
  (branch 7272 part825_853 part854_883)

private def part884_897 : Reader :=
  (branch 7346 (branch 7338 (branch 7334 (leaf 7332 block884 block884_valid) (branch 7336 (leaf 7334 block885 block885_valid) (leaf 7336 block886 block886_valid))) (branch 7342 (branch 7340 (leaf 7338 block887 block887_valid) (leaf 7340 block888 block888_valid)) (branch 7344 (leaf 7342 block889 block889_valid) (leaf 7344 block890 block890_valid)))) (branch 7353 (branch 7348 (leaf 7346 block891 block891_valid) (branch 7350 (leaf 7348 block892 block892_valid) (leaf 7350 block893 block893_valid))) (branch 7357 (branch 7355 (leaf 7353 block894 block894_valid) (leaf 7355 block895 block895_valid)) (branch 7359 (leaf 7357 block896 block896_valid) (leaf 7359 block897 block897_valid)))))

private def part898_912 : Reader :=
  (branch 7375 (branch 7367 (branch 7363 (leaf 7361 block898 block898_valid) (branch 7365 (leaf 7363 block899 block899_valid) (leaf 7365 block900 block900_valid))) (branch 7371 (branch 7369 (leaf 7367 block901 block901_valid) (leaf 7369 block902 block902_valid)) (branch 7373 (leaf 7371 block903 block903_valid) (leaf 7373 block904 block904_valid)))) (branch 7383 (branch 7379 (branch 7377 (leaf 7375 block905 block905_valid) (leaf 7377 block906 block906_valid)) (branch 7381 (leaf 7379 block907 block907_valid) (leaf 7381 block908 block908_valid))) (branch 7387 (branch 7385 (leaf 7383 block909 block909_valid) (leaf 7385 block910 block910_valid)) (branch 7389 (leaf 7387 block911 block911_valid) (leaf 7389 block912 block912_valid)))))

private def part884_912 : Reader :=
  (branch 7361 part884_897 part898_912)

private def part913_927 : Reader :=
  (branch 7405 (branch 7397 (branch 7393 (leaf 7391 block913 block913_valid) (branch 7395 (leaf 7393 block914 block914_valid) (leaf 7395 block915 block915_valid))) (branch 7401 (branch 7399 (leaf 7397 block916 block916_valid) (leaf 7399 block917 block917_valid)) (branch 7403 (leaf 7401 block918 block918_valid) (leaf 7403 block919 block919_valid)))) (branch 7413 (branch 7409 (branch 7407 (leaf 7405 block920 block920_valid) (leaf 7407 block921 block921_valid)) (branch 7411 (leaf 7409 block922 block922_valid) (leaf 7411 block923 block923_valid))) (branch 7417 (branch 7415 (leaf 7413 block924 block924_valid) (leaf 7415 block925 block925_valid)) (branch 7419 (leaf 7417 block926 block926_valid) (leaf 7419 block927 block927_valid)))))

private def part928_942 : Reader :=
  (branch 7435 (branch 7427 (branch 7423 (leaf 7421 block928 block928_valid) (branch 7425 (leaf 7423 block929 block929_valid) (leaf 7425 block930 block930_valid))) (branch 7431 (branch 7429 (leaf 7427 block931 block931_valid) (leaf 7429 block932 block932_valid)) (branch 7433 (leaf 7431 block933 block933_valid) (leaf 7433 block934 block934_valid)))) (branch 7443 (branch 7439 (branch 7437 (leaf 7435 block935 block935_valid) (leaf 7437 block936 block936_valid)) (branch 7441 (leaf 7439 block937 block937_valid) (leaf 7441 block938 block938_valid))) (branch 7447 (branch 7445 (leaf 7443 block939 block939_valid) (leaf 7445 block940 block940_valid)) (branch 7449 (leaf 7447 block941 block941_valid) (leaf 7449 block942 block942_valid)))))

private def part913_942 : Reader :=
  (branch 7421 part913_927 part928_942)

private def part884_942 : Reader :=
  (branch 7391 part884_912 part913_942)

private def part825_942 : Reader :=
  (branch 7332 part825_883 part884_942)

private def part707_942 : Reader :=
  (branch 7213 part707_824 part825_942)

private def part471_942 : Reader :=
  (branch 6974 part471_706 part707_942)

private def table : Reader :=
  (branch 6492 part000_470 part471_942)

def lookup (i : ℕ) : PrefixTicket :=
  if i < 7450 then (if i = 0 then seed000 else table.get i) else PrefixTicket.zero

theorem lookup_valid (i : ℕ) : (lookup i).valid := by
  unfold lookup
  split
  · split
    · exact seed000_valid
    · exact table.valid _
  · exact PrefixTicket.zero_valid

def allHigh : List PrefixTicket := List.ofFn (fun i : Fin 7450 => lookup i.val)

theorem allHigh_valid (r : PrefixTicket) (hr : r ∈ allHigh) : r.valid := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  exact lookup_valid _

theorem read_allHigh : PrefixTicket.readAt allHigh.toArray = lookup := by
  funext i
  unfold PrefixTicket.readAt allHigh
  rw [List.getElem?_toArray]
  by_cases hi : i < 7450
  · rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hi),
        Option.getD_some, List.getElem_ofFn]
  · rw [List.getElem?_eq_none (by simpa only [List.length_ofFn] using le_of_not_gt hi),
        Option.getD_none]
    simp only [lookup, if_neg hi]

end
end Second.Frames.MiddlePrefixHigh
