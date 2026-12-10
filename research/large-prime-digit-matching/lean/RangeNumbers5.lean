import RangeIndex
import RationalRecords
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace RationalSparse.Range
def tree010 : Tree := .b 7 [.b 7 [.c [3,41,4,5,7,18],.c [7,9,19,37,1,36],.c [7,9,41,1,4,33],.c [7,9,1,10,19,20],.c [7,9,1,4,19,26],.c [7,3,25,35,4,5],.c [7,9,1,4,19,26]],.b 7 [.c [7,9,41,19,36,4],.c [7,9,41,19,1,10],.c [7,9,41,1,4,33],.c [7,41,9,19,1,10],.c [7,9,41,19,1,4],.c [7,25,35,3,2,21],.c [7,4,41,19,1,9]],.b 7 [.c [7,3,41,4,5,17],.c [7,3,25,5,4,17],.c [7,9,41,1,4,33],.c [7,3,25,5,17,20],.c [7,3,25,4,36,26],.c [7,3,25,33,36,4],.c [7,3,25,4,5,26]],.b 7 [.c [7,4,5,9,41,19],.c [7,36,9,41,19,33],.c [7,4,5,9,41,17],.c [7,36,41,9,19,33],.c [7,4,41,19,1,9],.c [7,4,5,3,25,35],.c [7,4,41,19,1,21]],.b 7 [.c [7,9,41,19,33,42],.c [7,9,41,19,1,10],.c [7,9,41,1,4,33],.c [7,41,19,1,10,9],.c [7,9,41,19,1,4],.c [7,25,35,3,5,4],.c [7,41,9,19,1,4]],.b 7 [.c [7,9,41,19,4,5],.c [7,9,41,19,1,10],.c [7,9,41,1,4,33],.c [7,9,41,19,1,10],.c [7,9,41,19,1,4],.c [7,41,3,33,36,4],.c [7,9,41,19,1,4]],.b 7 [.c [7,9,41,19,4,5],.c [7,41,19,9,1,10],.c [7,9,41,1,10,20],.c [7,41,19,1,10,18],.c [7,41,9,19,1,4],.c [7,25,35,3,4,5],.c [7,41,19,1,4,9]]]
theorem pass010 : Refutes rec010 := from_check rec010 tree010 (by decide +kernel)
def tree012 : Tree := .b 9 [.b 9 [.c [9,19,33,8,5,20],.c [9,19,33,5,8,18],.c [9,35,8,5,20,34],.c [9,35,1,10,24,34],.c [9,19,33,8,40,21],.c [9,35,1,10,24,34],.c [9,35,1,8,26,37]],.b 9 [.c [9,19,33,40,21,2],.c [9,19,33,40,8,5],.c [9,35,8,5,37,20],.c [9,35,1,10,24,34],.c [9,19,33,21,40,2],.c [9,35,1,10,24,34],.c [9,35,1,8,21,34]],.b 9 [.c [3,33,8,5,20,42],.c [9,33,8,40,1,26],.b 9 [.c [3,49,8,5,20],.c [9,49,8,1,26],.c [9,49,8,5,20],.c [9,1,10,24,49],.c [9,1,8,49,26],.c [9,1,10,49,24],.c [9,1,8,49,26]],.c [9,1,10,24,33,42],.c [9,1,8,26,40,33],.c [9,1,10,24,33,42],.c [9,1,8,26,40,33]],.b 9 [.c [9,19,8,5,40,18],.c [9,8,5,19,40,18],.c [9,8,5,35,37,40],.c [9,19,5,8,33,40],.c [9,19,2,21,33,24],.c [9,35,1,10,24,37],.c [9,8,1,35,21,34]],.b 9 [.c [9,19,33,42,5,8],.c [9,19,5,8,18,33],.c [9,35,37,40,18,4],.c [9,35,1,10,24,34],.c [9,19,33,42,8,18],.c [9,35,1,10,24,34],.c [9,35,1,8,18,37]],.b 9 [.c [9,19,8,5,18,37],.c [9,8,5,19,18,37],.c [9,40,8,5,37,17],.c [9,19,5,8,33,42],.c [9,8,1,35,21,34],.b 3 [.c [9,58,8,5,17],.c [5,8,17,9,58],.c [1,10,25,35,58],.c [9,56,1,8,21],.c [25,58,1,10,18],.c [25,58,1,49,10],.c [9,56,1,8,21]],.c [9,8,1,35,21,34]],.b 9 [.c [9,19,5,8,18,37],.c [9,19,5,8,18,37],.c [9,8,5,17,37,40],.c [9,5,19,8,33,40],.c [9,19,8,40,20,33],.c [9,10,1,35,20,37],.c [9,8,1,35,37,40]]]
theorem pass012 : Refutes rec012 := from_check rec012 tree012 (by decide +kernel)
def tree030 : Tree := .b 5 [.b 5 [.c [5,7,39,8,40,33],.c [5,7,39,8,40,1],.c [5,7,39,8,40,33],.c [5,7,39,8,40,1],.c [5,8,40,23,1,6],.c [5,7,39,24,1,6],.c [5,7,39,8,40,1]],.b 5 [.c [5,7,39,8,40,2],.c [5,7,39,8,40,1],.c [5,7,39,8,40,1],.c [5,7,39,8,40,1],.c [5,8,40,23,1,6],.c [5,7,39,24,1,6],.c [5,7,39,8,40,1]],.b 5 [.c [5,7,39,8,40,9],.c [5,7,39,8,40,1],.c [5,7,39,8,40,1],.c [5,7,39,8,40,9],.c [5,8,40,23,1,6],.c [5,7,39,24,1,6],.c [5,7,39,8,40,1]],.b 5 [.c [5,7,39,8,40,2],.c [5,7,39,8,40,1],.c [5,7,39,8,40,2],.c [5,7,39,8,40,1],.c [5,8,40,23,1,6],.c [5,7,39,24,1,6],.c [5,7,39,8,40,1]],.c [5,23,8,1,6,18,25],.c [5,24,7,1,6,18,25],.b 5 [.c [5,7,39,8,40,9],.c [5,7,39,8,40,9],.c [5,7,39,8,40,41],.c [5,7,39,8,40,9],.c [5,8,40,23,9,1],.c [5,7,39,24,9,1],.c [5,7,39,8,40,41]]]
theorem pass030 : Refutes rec030 := from_check rec030 tree030 (by decide +kernel)
def tree031 : Tree := .b 7 [.b 7 [.c [7,8,40,33,3,10],.c [7,8,40,33,1,6],.c [7,40,8,33,1,10],.c [7,8,40,1,6,26],.c [7,8,40,1,10,19],.c [7,24,1,6,19,26],.c [7,8,40,1,6,21]],.b 7 [.c [7,8,40,34,2,3],.c [7,8,40,34,3,10],.c [7,8,40,1,10,21],.c [7,8,40,1,6,19],.c [7,8,40,2,5,19],.c [7,24,2,3,21,22],.c [7,8,40,2,3,21]],.b 7 [.c [7,40,8,3,10,18],.c [7,8,40,3,10,17],.c [7,40,8,37,38,17],.c [7,8,40,3,2,26],.c [7,8,40,35,1,10],.c [7,24,3,2,17,26],.c [7,8,40,3,2,21]],.b 7 [.c [7,8,40,5,6,18],.c [7,8,40,5,6,17],.c [7,8,40,5,2,22],.c [7,8,40,37,1,6],.c [7,8,40,5,2,19],.c [7,24,5,2,17,22],.c [7,8,40,37,1,6]],.b 7 [.c [7,8,40,3,10,21],.c [7,8,40,6,5,17],.c [7,8,40,38,1,6],.c [7,8,40,3,2,17],.c [7,8,40,38,1,10],.c [7,24,6,1,18,21],.c [7,8,40,6,1,21]],.b 7 [.c [7,8,40,3,10,18],.c [7,8,40,3,10,17],.c [7,8,40,1,10,21],.c [7,8,40,1,6,19],.c [7,8,40,1,10,18],.c [7,40,1,6,18,19],.c [7,8,40,1,6,18]],.b 7 [.c [7,8,40,5,6,19],.c [7,8,40,10,3,17],.c [7,8,40,5,2,17],.c [7,8,40,42,1,6],.c [7,8,40,10,1,19],.c [7,24,10,1,18,19],.c [7,8,40,42,1,6]]]
theorem pass031 : Refutes rec031 := from_check rec031 tree031 (by decide +kernel)
def tree041 : Tree := .b 2 [.c [2,5,7,17,3],.c [2,5,7,1,9],.c [2,21,7,1,9],.c [2,23,5,1,9],.c [2,5,7,25,1]]
theorem pass041 : Refutes rec041 := from_check rec041 tree041 (by decide +kernel)
def tree050 : Tree := .b 7 [.c [7,8,10,17,2,3],.c [7,8,10,18,1,6],.c [7,8,10,19,1,6],.c [7,8,10,22,2,3],.c [7,24,10,1,6,18],.c [7,26,8,1,6,18]]
theorem pass050 : Refutes rec050 := from_check rec050 tree050 (by decide +kernel)
def tree054 : Tree := .b 8 [.c [8,17,2,3],.b 8 [.c [8,2,3],.c [8,6,1],.c [8,1,6],.c [8,2,33]],.c [8,19,1,6],.b 8 [.c [8,2,3],.c [8,6,35],.c [8,6,1],.c [8,2,3]]]
theorem pass054 : Refutes rec054 := from_check rec054 tree054 (by decide +kernel)
def tree063 : Tree := .b 5 [.c [5,6,7,17,2],.c [5,6,7,1,4],.c [5,6,7,20,1],.c [5,22,7,1,4],.c [5,23,6,1,4]]
theorem pass063 : Refutes rec063 := from_check rec063 tree063 (by decide +kernel)
def tree071 : Tree := .b 5 [.b 5 [.c [5,7,39,33],.c [5,7,39,33],.c [5,7,39,1],.c [5,23,1,8],.c [5,7,39,1]],.b 5 [.c [5,7,39,8],.c [5,7,39,1],.c [5,7,39,1],.c [5,23,1,8],.c [5,7,39,1]],.b 5 [.c [5,7,39,4],.c [5,7,39,8],.c [5,7,39,1],.c [5,23,1,8],.c [5,7,39,1]],.c [5,23,1,8,18],.b 5 [.c [5,7,39,8],.c [5,7,39,8],.c [5,7,39,40],.c [5,23,8,1],.c [5,7,39,40]]]
theorem pass071 : Refutes rec071 := from_check rec071 tree071 (by decide +kernel)
def tree080 : Tree := .b 7 [.b 7 [.c [7,9,41,22,33],.c [7,9,41,22,1],.c [7,1,8,9,22],.c [7,1,8,9,41],.c [7,1,6,25,38],.c [7,1,8,6,25]],.b 7 [.c [7,9,41,22,2],.c [7,9,41,22,1],.c [7,1,8,9,22],.c [7,9,41,1,8],.c [7,9,41,22,24],.c [7,25,38,6,1]],.b 7 [.c [7,9,22,4,40],.c [7,8,1,6,25],.c [7,9,22,1,8],.c [7,9,41,1,8],.c [7,9,22,1,33],.c [7,6,25,38,1]],.b 7 [.c [7,6,8,25,40],.c [7,6,8,1,25],.c [7,6,41,1,8],.c [7,9,41,1,8],.c [7,6,1,25,33],.c [7,6,1,8,18]],.b 7 [.c [7,8,6,25,38],.c [7,8,1,6,25],.c [7,9,41,22,8],.c [7,8,1,9,41],.c [7,9,41,22,40],.c [7,8,1,6,25]],.c [7,25,6,1,8,18]]
theorem pass080 : Refutes rec080 := from_check rec080 tree080 (by decide +kernel)
def tree081 : Tree := .b 7 [.b 7 [.c [10,42,41,22,4,7],.c [10,42,7,9,41,22],.c [7,10,42,1,8,9],.c [7,10,42,1,8,9],.c [7,10,42,1,6,25],.c [7,10,42,1,8,6],.c [7,26,1,8,6,25]],.b 7 [.c [10,42,7,9,41,22],.c [7,10,42,9,41,22],.c [7,10,42,1,8,9],.c [7,10,42,9,41,1],.c [7,10,42,9,41,22],.c [7,10,42,25,38,6],.c [7,26,9,41,22,1]],.b 7 [.c [7,10,42,9,17,22],.c [7,10,42,8,1,6],.c [7,10,42,9,22,1],.c [7,10,42,9,41,1],.c [7,10,42,9,22,1],.c [7,10,42,6,25,38],.c [7,26,9,22,1,8]],.b 7 [.c [7,10,42,6,8,25],.c [7,10,42,6,8,1],.c [7,10,42,6,41,1],.c [7,9,10,42,41,1],.c [7,10,42,6,1,25],.c [7,10,42,6,1,8],.c [7,26,6,1,8,18]],.b 7 [.c [7,10,42,8,6,25],.c [7,10,42,8,1,6],.c [7,10,42,9,41,22],.c [7,10,42,8,1,9],.c [10,42,9,41,22,40],.c [10,42,8,1,6,25],.c [26,7,8,1,6,25]],.c [7,10,25,6,1,8,18],.c [7,26,9,22,17,24,2]]
theorem pass081 : Refutes rec081 := from_check rec081 tree081 (by decide +kernel)
def tree091 : Tree := .b 7 [.b 7 [.c [10,42,41,7,9],.c [10,42,41,7,9],.c [7,9,41,10,42],.c [7,9,41,10,42],.c [7,10,42,25,1],.c [7,9,41,26,1]],.b 7 [.c [10,42,41,7,9],.c [7,9,41,10,42],.c [7,9,41,10,42],.c [7,9,41,10,42],.c [7,10,42,25,1],.c [7,9,41,26,1]],.b 7 [.c [7,9,41,10,42],.c [7,9,41,10,42],.c [7,9,41,10,42],.c [7,9,41,10,42],.c [7,10,42,25,1],.c [7,9,41,26,1]],.b 7 [.c [7,9,41,10,42],.c [7,9,41,10,42],.c [7,9,41,10,42],.c [9,10,41,42,40],.c [10,25,42,8,1],.c [9,26,41,8,1]],.c [7,25,10,1,8,18],.c [7,26,9,1,8,18]]
theorem pass091 : Refutes rec091 := from_check rec091 tree091 (by decide +kernel)
def tree097 : Tree := .c [1,2,5,6]
theorem pass097 : Refutes rec097 := from_check rec097 tree097 (by decide +kernel)
def tree100 : Tree := .b 6 [.c [7,8,6,9,17,2,5],.b 7 [.c [7,6,8,40,9,39],.c [7,8,40,9,39,5],.c [7,6,8,40,9,41],.c [7,8,9,22,10,21],.c [7,6,9,24,39,1],.c [7,8,40,25,2,5],.c [7,8,40,9,1,39]],.c [7,8,6,9,21,1,10],.c [6,23,8,9,1,10,18],.c [24,7,9,6,1,10,18],.b 25 [.c [6,9,7,23,8,24],.c [6,9,7,23,24,8],.c [6,9,7,23,8,24],.c [9,7,23,24,1,17],.c [6,9,8,24,23,1],.c [6,9,7,23,24,1],.c [6,9,7,23,24,8]],.c [7,8,9,6,26,2,5]]
theorem pass100 : Refutes rec100 := from_check rec100 tree100 (by decide +kernel)
def tree106 : Tree := .b 6 [.c [6,17,2,5],.c [6,18,1,10],.c [6,21,1,10],.c [6,26,2,5]]
theorem pass106 : Refutes rec106 := from_check rec106 tree106 (by decide +kernel)
def tree110 : Tree := .c [1,2,5,7,9]
theorem pass110 : Refutes rec110 := from_check rec110 tree110 (by decide +kernel)
def tree118 : Tree := .c [1,2,6,7,9]
theorem pass118 : Refutes rec118 := from_check rec118 tree118 (by decide +kernel)
def tree124 : Tree := .c [1,2,6,10]
theorem pass124 : Refutes rec124 := from_check rec124 tree124 (by decide +kernel)
def tree137 : Tree := .b 1 [.b 1 [.c [1,4,5,6],.c [1,20,3,10],.c [1,4,3,35],.c [1,4,3,10],.c [1,4,3,36]],.c [1,20,3,22,10],.b 1 [.c [1,4,5,36],.c [1,20,5,6],.c [1,4,3,10],.c [1,4,3,10],.c [1,4,5,6]],.c [1,4,22,3,10],.c [1,4,26,5,6]]
theorem pass137 : Refutes rec137 := from_check rec137 tree137 (by decide +kernel)
def tree138 : Tree := .c [1,3,4,5,7]
theorem pass138 : Refutes rec138 := from_check rec138 tree138 (by decide +kernel)
def tree143 : Tree := .b 4 [.c [4,5,7,17,3],.c [4,5,7,1,9],.c [4,21,7,1,9],.c [4,23,5,1,9],.c [4,5,7,25,1]]
theorem pass143 : Refutes rec143 := from_check rec143 tree143 (by decide +kernel)
def tree144 : Tree := .b 4 [.c [4,7,10,5,17,3],.c [4,5,7,10,1,9],.c [4,21,7,10,1,9],.c [4,23,5,10,1,9],.c [4,5,7,10,25,1],.c [4,7,21,26,1,9]]
theorem pass144 : Refutes rec144 := from_check rec144 tree144 (by decide +kernel)
def tree170 : Tree := .c [1,3,5,7,10]
theorem pass170 : Refutes rec170 := from_check rec170 tree170 (by decide +kernel)
def tree178 : Tree := .b 7 [.c [7,8,10,17,3],.c [7,8,10,1,9],.c [7,24,10,1,9],.c [7,8,10,25,1],.c [7,26,8,1,9]]
theorem pass178 : Refutes rec178 := from_check rec178 tree178 (by decide +kernel)
def tree183 : Tree := .b 1 [.c [1,5,7,24,20,6],.c [1,21,7,8,4,9],.c [1,5,7,8,4,9],.c [1,23,5,8,4,9],.c [1,24,5,7,4,9],.c [1,5,7,8,25,4]]
theorem pass183 : Refutes rec183 := from_check rec183 tree183 (by decide +kernel)
def tree190 : Tree := .c [1,4,5,7]
theorem pass190 : Refutes rec190 := from_check rec190 tree190 (by decide +kernel)
def tree202 : Tree := .c [1,4,6,7,8,10]
theorem pass202 : Refutes rec202 := from_check rec202 tree202 (by decide +kernel)
def tree212 : Tree := .c [1,4,7,9]
theorem pass212 : Refutes rec212 := from_check rec212 tree212 (by decide +kernel)
def tree220 : Tree := .c [1,5,6,7,10]
theorem pass220 : Refutes rec220 := from_check rec220 tree220 (by decide +kernel)
def tree228 : Tree := .c [1,6,7,8,9,10]
theorem pass228 : Refutes rec228 := from_check rec228 tree228 (by decide +kernel)
def tree236 : Tree := .c [1,9,10]
theorem pass236 : Refutes rec236 := from_check rec236 tree236 (by decide +kernel)
def tree239 : Tree := .b 7 [.b 7 [.c [7,34,8,3,21,38],.c [7,2,8,22,21,40],.c [7,34,40,2,6,26],.c [7,2,6,24,19,34],.c [7,2,8,22,21,40],.c [7,2,6,24,21,34],.c [7,2,6,24,21,34]],.b 7 [.c [7,3,8,26,18,37],.c [7,2,8,21,34,22],.c [7,3,10,24,18,35],.c [7,2,6,24,21,34],.c [7,2,8,21,34,22],.c [7,2,6,24,21,34],.c [7,2,6,24,21,34]],.b 7 [.c [7,8,3,26,40,18],.c [7,2,8,34,40,19],.c [7,34,40,2,6,26],.c [7,2,6,19,34,26],.c [7,8,2,34,40,19],.c [7,2,6,21,34,24],.c [7,8,2,34,40,19]],.b 7 [.c [7,5,6,24,18,35],.c [7,2,8,19,34,26],.c [7,5,6,24,18,35],.c [7,2,6,19,24,34],.c [7,2,10,24,19,34],.c [7,2,10,24,19,34],.c [7,2,6,24,34,38]],.b 7 [.c [7,3,8,18,26,35],.c [7,2,8,21,34,38],.c [7,3,10,18,24,35],.c [7,2,6,21,24,34],.c [7,2,8,21,34,38],.c [7,2,6,21,24,34],.c [7,2,6,21,24,34]],.b 7 [.c [7,8,3,18,26,35],.c [7,8,2,19,26,34],.c [7,40,34,2,6,26],.c [7,8,2,19,26,34],.c [7,8,2,19,26,34],.c [7,40,2,6,21,34],.c [7,8,40,2,34,19]],.b 7 [.c [7,5,6,18,24,35],.c [7,2,10,19,24,34],.c [7,5,6,18,24,35],.c [7,2,6,19,24,34],.c [7,2,10,19,24,34],.c [7,10,2,19,24,38],.c [7,8,22,3,18,36]]]
theorem pass239 : Refutes rec239 := from_check rec239 tree239 (by decide +kernel)
def tree257 : Tree := .b 3 [.b 7 [.c [7,9,10,42,8],.c [7,9,10,19,4],.c [7,9,10,42,2],.c [7,3,9,10,42],.c [7,10,42,25,2],.c [7,3,9,26,39]],.c [7,9,3,2,8,10],.c [3,23,9,10,2,8],.c [3,7,9,10,24,2],.c [25,7,10,2,3,8],.c [3,26,7,9,2,8]]
theorem pass257 : Refutes rec257 := from_check rec257 tree257 (by decide +kernel)
def tree262 : Tree := .b 7 [.b 7 [.c [7,8,40,34,37,5],.c [7,8,40,2,9,10],.c [7,8,40,2,9,10],.c [7,8,40,2,9,5],.c [7,24,2,9,5,26],.c [7,8,40,2,5,26],.c [7,8,40,2,9,5]],.b 7 [.c [7,8,40,5,9,26],.c [7,40,8,2,9,10],.c [7,8,40,2,9,10],.c [7,8,40,2,9,5],.c [7,24,2,9,5,26],.c [7,40,8,25,34,2],.c [7,8,40,5,2,9]],.c [7,8,21,10,18,3,25],.b 7 [.c [7,8,40,5,6,26],.c [7,8,40,2,9,10],.c [7,8,40,10,2,9],.c [7,8,40,2,9,5],.c [7,24,2,9,5,19],.c [7,8,40,2,5,26],.c [7,8,40,2,9,5]],.c [7,24,2,9,5,19,26],.b 7 [.c [7,8,40,9,5,26],.c [7,40,8,9,2,10],.c [7,8,40,9,2,10],.c [7,8,40,9,2,5],.c [24,7,9,2,5,26],.c [7,40,8,41,37,5],.c [7,8,9,2,5,26]],.c [7,8,26,5,18,6,25]]
theorem pass262 : Refutes rec262 := from_check rec262 tree262 (by decide +kernel)
def tree272 : Tree := .c [2,3,5,7,8,10]
theorem pass272 : Refutes rec272 := from_check rec272 tree272 (by decide +kernel)
def tree280 : Tree := .c [2,3,6,7]
theorem pass280 : Refutes rec280 := from_check rec280 tree280 (by decide +kernel)
def tree282 : Tree := .b 7 [.c [7,8,18,3,6],.c [7,8,19,2,9],.c [7,8,22,2,9],.c [7,24,2,9,19],.c [7,8,25,3,6]]
theorem pass282 : Refutes rec282 := from_check rec282 tree282 (by decide +kernel)
def tree285 : Tree := .b 7 [.c [7,18,3,6],.c [7,19,2,9],.c [7,22,2,9],.c [7,25,3,6]]
theorem pass285 : Refutes rec285 := from_check rec285 tree285 (by decide +kernel)
def tree292 : Tree := .c [2,3,7,9]
theorem pass292 : Refutes rec292 := from_check rec292 tree292 (by decide +kernel)
def tree300 : Tree := .b 7 [.b 7 [.c [7,9,41,22,34,40],.c [7,9,41,22,2,10],.c [7,2,6,25,38,34],.c [7,2,8,9,41,34],.c [7,2,6,25,38,34],.c [7,2,6,25,38,34],.c [7,2,6,25,38,34]],.b 7 [.c [7,9,22,8,5,40],.c [7,9,22,2,10,34],.c [7,2,6,25,38,34],.c [7,9,41,2,8,34],.c [7,9,22,2,10,34],.c [7,6,25,38,2,34],.c [7,8,2,6,25,38]],.b 7 [.c [7,9,41,22,18,37],.c [7,9,41,22,2,10],.c [7,9,41,22,2,8],.c [7,9,41,2,8,34],.c [7,9,41,22,24,10],.c [7,25,38,6,2,34],.c [7,9,41,22,8,2]],.b 7 [.c [7,6,8,5,18,25],.c [7,6,41,34,40,2],.c [7,6,2,8,21,34],.c [7,9,41,2,8,34],.c [7,6,2,10,24,25],.c [7,6,2,8,21,34],.c [7,6,2,8,21,34]],.b 7 [.c [7,8,5,6,25,38],.c [7,9,41,22,8,5],.c [7,8,2,6,25,38],.c [7,8,2,9,41,40],.c [7,40,38,25,6,2],.c [7,8,2,6,25,38],.c [7,8,2,6,25,38]],.c [7,25,6,2,21,10,24],.b 7 [.c [7,9,41,22,18,5],.c [7,9,41,22,8,5],.c [7,9,41,22,2,8],.c [7,9,41,2,10,24],.c [7,9,22,24,42,34],.c [7,25,38,42,6,24],.c [7,9,41,22,8,2]]]
theorem pass300 : Refutes rec300 := from_check rec300 tree300 (by decide +kernel)
def tree316 : Tree := .c [2,4,5,9]
theorem pass316 : Refutes rec316 := from_check rec316 tree316 (by decide +kernel)
def tree324 : Tree := .b 6 [.c [6,7,10,18,4],.c [6,7,10,2,8],.c [6,23,10,2,8],.c [6,7,10,24,2],.c [6,26,7,2,8]]
theorem pass324 : Refutes rec324 := from_check rec324 tree324 (by decide +kernel)
def tree330 : Tree := .b 7 [.c [7,9,18,4],.c [7,9,2,8],.c [7,9,24,2],.c [7,25,2,8]]
theorem pass330 : Refutes rec330 := from_check rec330 tree330 (by decide +kernel)
def tree336 : Tree := .c [2,5,6,7,8,9]
theorem pass336 : Refutes rec336 := from_check rec336 tree336 (by decide +kernel)
def tree344 : Tree := .c [2,5,7,8,9]
theorem pass344 : Refutes rec344 := from_check rec344 tree344 (by decide +kernel)
def tree352 : Tree := .c [2,6,9,10]
theorem pass352 : Refutes rec352 := from_check rec352 tree352 (by decide +kernel)
def tree360 : Tree := .b 7 [.b 7 [.c [7,35,4,10,21],.c [7,3,10,24,21],.c [7,3,8,26,20],.c [7,35,3,8,26],.c [7,3,10,20,22],.c [7,3,8,21,22]],.b 7 [.c [7,4,10,22,21],.c [7,36,3,10,21],.c [7,4,6,26,19],.c [7,4,10,19,24],.c [7,36,3,10,22],.c [7,4,6,21,24]],.b 7 [.c [7,5,8,22,20],.c [7,5,6,24,19],.c [7,37,3,8,20],.c [7,5,8,19,26],.c [7,5,6,20,26],.c [7,37,3,8,22]],.b 7 [.c [7,38,4,6,21],.c [7,3,10,21,24],.c [7,3,8,20,26],.c [7,38,4,10,24],.c [7,6,5,20,26],.c [7,6,4,21,24]],.b 7 [.c [7,4,10,21,22],.c [7,40,3,8,21],.c [7,4,6,19,26],.c [7,8,5,19,26],.c [7,40,3,10,22],.c [7,8,3,21,22]],.b 7 [.c [7,5,8,20,22],.c [7,5,6,19,24],.c [7,42,3,8,20],.c [7,10,4,19,24],.c [7,10,3,20,22],.c [7,42,3,8,22]]]
theorem pass360 : Refutes rec360 := from_check rec360 tree360 (by decide +kernel)
def tree362 : Tree := .b 7 [.c [7,4,9,10,21,22],.c [7,20,9,3,10,21],.c [7,4,9,3,10,21],.c [7,4,9,19,5,26],.c [7,25,4,3,10,21],.c [7,4,9,3,21,22]]
theorem pass362 : Refutes rec362 := from_check rec362 tree362 (by decide +kernel)
def tree368 : Tree := .b 4 [.b 4 [.c [4,10,9,41],.c [4,3,9,10],.c [4,35,41,3],.c [4,3,10,35],.c [4,3,35,41]],.c [4,3,9,10,21],.b 4 [.c [41,4,9,10],.c [41,4,9,3],.c [4,41,3,10],.c [41,4,3,10],.c [41,4,3,9]],.c [4,25,3,10,21],.b 4 [.c [4,10,41,9],.c [4,10,3,9],.c [4,41,42,10],.c [4,10,3,41],.c [4,3,9,41]]]
theorem pass368 : Refutes rec368 := from_check rec368 tree368 (by decide +kernel)
def tree373 : Tree := .c [3,4,5,7,9,10]
theorem pass373 : Refutes rec373 := from_check rec373 tree373 (by decide +kernel)
def tree386 : Tree := .c [3,5,6,7,8,9]
theorem pass386 : Refutes rec386 := from_check rec386 tree386 (by decide +kernel)
def tree398 : Tree := .c [3,5,7,9,10]
theorem pass398 : Refutes rec398 := from_check rec398 tree398 (by decide +kernel)
def tree405 : Tree := .b 6 [.c [6,7,20,5,8],.c [6,7,21,4,10],.c [6,23,4,10,21],.c [6,7,24,4,10],.c [6,7,26,5,8]]
theorem pass405 : Refutes rec405 := from_check rec405 tree405 (by decide +kernel)
def tree412 : Tree := .b 9 [.c [9,20,5,8],.c [9,21,4,10],.c [9,24,4,10],.c [9,26,5,8]]
theorem pass412 : Refutes rec412 := from_check rec412 tree412 (by decide +kernel)
def tree414 : Tree := .c [4,6,7]
theorem pass414 : Refutes rec414 := from_check rec414 tree414 (by decide +kernel)
def tree415 : Tree := .b 7 [.c [7,20,6],.c [7,4,9],.c [7,25,4]]
theorem pass415 : Refutes rec415 := from_check rec415 tree415 (by decide +kernel)
def tree427 : Tree := .c [4,8,9]
theorem pass427 : Refutes rec427 := from_check rec427 tree427 (by decide +kernel)
def tree435 : Tree := .c [5,6,7,8,10]
theorem pass435 : Refutes rec435 := from_check rec435 tree435 (by decide +kernel)
def tree443 : Tree := .c [5,6,9]
theorem pass443 : Refutes rec443 := from_check rec443 tree443 (by decide +kernel)
def tree451 : Tree := .c [7,8,9,10]
theorem pass451 : Refutes rec451 := from_check rec451 tree451 (by decide +kernel)
theorem passBatch5 : ∀ b ∈ batch5, Refutes b := by
  refine List.forall_mem_cons.mpr ⟨pass010,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass012,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass030,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass031,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass041,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass050,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass054,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass063,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass071,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass080,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass081,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass091,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass097,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass100,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass106,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass110,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass118,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass124,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass137,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass138,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass143,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass144,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass170,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass178,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass183,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass190,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass202,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass212,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass220,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass228,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass236,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass239,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass257,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass262,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass272,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass280,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass282,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass285,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass292,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass300,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass316,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass324,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass330,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass336,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass344,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass352,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass360,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass362,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass368,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass373,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass386,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass398,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass405,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass412,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass414,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass415,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass427,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass435,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass443,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass451,?_⟩
  simp

end RationalSparse.Range
